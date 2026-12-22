































                        return false;
                        return None;
                    break;
                    depth += 1;
                    let [s] = self.branches(phi)[..] else {
                    let dom = self.m.pi_dom(ty);
                    let Some((v, is_type, depth)) = self.part_shown(depth, form, k) else {
                    let start = self.m.app(self.m.part(v, 2), self.m.part(v, 0));
                    let there = self.m.open(there);
                    let there = self.m.subst(ty, s);
                    let x = self.m.variable(depth, dom).1;
                    part = self.see(depth, v, is_type);
                    return true;
                    self.keys.seen[seen as usize].parts[k] = part;
                    self.m.pi_cod(there, Val::STAR)
                    self.m.pi_cod(ty, x)
                    work.extend([start, self.m.part(v, 3)]);
                    };
                    };
                && !self.may_yet_compute(own)
                && !self.may_yet_compute(theirs);
                && theirs != 0
                ((k < parts.len()).then(|| parts.get(k))?, false, depth)
                (if a_type { key } else { Key::Any }, v)
                (Key::Data(d.0, sort), &it.params[..], indices)
                (m.eval_in(m.scope_of(form), first), true, depth)
                (m.eval_with(at, &[x], second), true, depth + 1)
                (self.m.family(form, dims), true, depth + n)
                .any(|it| self.may_yet_compute(it.word()))
                .get(k)
                .is_some()
                .iter()
                .map(|&ty| self.m.node(self.m.terms.head_of(ty)));
                _ => return Some((ty, depth)),
                _ => {}
                break;
                break;
                continue;
                continue;
                else {
                end = self.keys.rows.len();
                end = self.keys.rows.len();
                if part == 0 {
                if self.apart(next, part) {
                let (Some(p), Some(q)) = (self.part_shown(a.1, x, k), self.part_shown(b.1, y, k))
                let a_type = self.m.force(ty).as_universe().is_some();
                let at = m.scope_of(form);
                let dims = self.m.new_dims(depth, form);
                let first = m.eval_in(at, first);
                let indices = it.sorts[sort as usize].indices.len();
                let it = self.m.data(d);
                let mut part = self.keys.seen[seen as usize].parts[k];
                let ty = self.m.type_of(v);
                let x = m.variable(depth, first).1;
                return (Key::Any, v);
                return false;
                return true;
                return true;
                self.keys.rows.push(1);
                self.m.aux(v),
                self.m.part(v, 1).as_nat().expect("a sort") as u32,
                Some(Kind::StuckTCoe | Kind::StuckCoe) => {
                Some(Kind::Var) if self.m.aux(v) >= OWN => return true,
                View::Pi(..) => return None,
                View::Pi(..) if cube && let Some(phi) = self.partial(ty) => {
                View::Pi(dom, _) if cube || self.is_a_term(dom) => {
                View::Sub(base, ..) => base,
                work.push(((p.0, p.2), (q.0, q.2), p.1));
                }
                }
                }
                }
                }
                };
            && self.is_a_term(dom)
            ),
            ..self
            0
            0
            [from, el.m.of_items.keys.len()].map(|n| n as u64)
            [p, q] = [p, q].map(|row| row + (self.keys.rows[row as usize] & SIZE) as u32);
            _ => Key::Stuck,
            _ => return false,
            _ => return None,
            _ if !v.stuck() || v.meta() && self.m.blocker(v).is_some() => Key::Any,
            depth,
            el.m.of_items.keys.extend(el.keys.rows.drain(at..));
            end = cod;
            end.map(|(end, depth)| el.lay_rows(depth, end, true, DOWN))
            false => (Key::Record(id).word() == head).then(|| Kernel::Record(data())),
            for k in 0.. {
            form,
            if [own, theirs]
            if below > SIZE {
            if let Some(Node::Record(..) | Node::Data(..)) = of {
            if let View::Data(..) = self.m.view(ty) {
            if matches!(own, Key::Any | Key::Stuck) || theirs == Key::Any || !seen.insert((x, y)) {
            if next == row + (own & SIZE) as u32 {
            if own != theirs {
            if self.keys.rows[from] > SIZE {
            if self.keys.rows[from] > SIZE {
            if self.rows_apart(p, q) {
            key = Key::Any;
            key => (key, v),
            key @ (Key::Def(_) | Key::Var(_) | Key::Stuck) if !is_type => {
            key,
            Key::Any => (0, 0, 0),
            Key::Data(d, sort) => (1, d, sort),
            Key::Def(d) => (5, d, 0),
            Key::Former(k, n) => (3, n, k.into()),
            Key::Record(r) => (2, r, 0),
            Key::Stuck => (7, 0, 0),
            Key::Var(OWN..) => (Key::Any, v),
            Key::Var(x) => (6, x, 0),
            let (at, from) = (at as usize, el.m.of_items.keys.len());
            let [(own, x), (theirs, y)] = [a, b].map(|(v, _)| self.key_at(v, is_type));
            let at = antt_tree::looks::blindly(el, |el| &mut el.looks, |el| el.rows_of(ty, true));
            let below = self.keys.rows[next as usize];
            let end = el.end_of(ty, cube);
            let from = self.keys.rows.len();
            let from = self.keys.rows.len();
            let of = params
            let Some((part, is_type, depth)) = self.part_shown(depth, form, k) else {
            let theirs = it.key;
            let ty = el.m.def_type(d, Lenv::new(Levels::NONE, held));
            let ty = self.m.force(ty);
            let ty = self.m.type_of(v);
            let v = self.m.force(v);
            let v = self.m.stuck_head(v);
            match self.m.kind_of(v) {
            next += (below & SIZE) as u32;
            Node::Data(d, sort, _) => {
            Node::Lam(..) | Node::Rec(..) if args.is_empty() => (Key::Any, &[][..], 0),
            Node::Record(r, _) => (Key::Record(r.0), &self.m.record(r).params[..], 0),
            Node::Type(_) => (Key::Former(2, 0), &[][..], 0),
            Node::Var(_) | Node::Con(..) | Node::Nat(_) => (Key::Any, &[][..], 0),
            None => self.keys.rows.push(1),
            of_items: emptied(self.of_items),
            of_types: emptied(self.of_types),
            PARTS
            PARTS
            parts,
            return false;
            return false;
            return known;
            return None;
            return own > SIZE
            return Some(at as u32);
            return Some(known);
            return x > SIZE && y > SIZE && !self.may_yet_compute(x) && !self.may_yet_compute(y);
            self.keys.of_items.insert((g, held), at as u32);
            self.keys.rows.push(1);
            self.keys.rows.truncate(at);
            self.lay_rows(depth, part, is_type, down - 1);
            self.m.deeper();
            Some((end, depth)) => self.lay_rows(depth, end, true, DOWN),
            true => Some(Kernel::Sort(Sort { data: data(), sort })),
            ty = match self.m.view(ty) {
            ty = self.m.force(ty);
            View::App(f, _) if let View::Var(x) = self.m.view(f) => Key::Var(x),
            View::Data(.., parts) | View::Record(.., parts) => {
            View::Data(d, sort, ..) => Key::Data(d.0, sort),
            View::Ext(n, ..) => Key::Former(3, n),
            View::Ext(n, ..) if k == 0 => {
            View::Function if self.m.kind(v) == Kind::DataPart => Key::Data(
            View::Function if self.m.kind(v) == Kind::RecordPart => Key::Record(self.m.aux(v)),
            View::Pi(..) => Key::Former(0, 0),
            View::Record(r, ..) => Key::Record(r.0),
            View::RecTy(_, &[first, ..]) if k == 0 => {
            View::RecTy(_, &[first, second, ..]) if k == 1 => {
            View::RecTy(labels, _) => Key::Former(1, labels.0),
            View::Rigid(d, ..) => Key::Def(d.0),
            View::Rigid(d, ..) if self.m.is_op(d) => Key::Any,
            View::Type(_) => Key::Former(2, 0),
            View::Var(x) => Key::Var(x),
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
            }
            }
            } else if !self.lay_rows_of_a_text(part, down - 1) {
            };
            };
        (self.keys.rows).extend(&self.m.of_items.keys[from as usize..to as usize]);
        (self.keys.seen).push(Seen {
        // (a cell keeps the folded form if it is opened first)
        [whole, if parts { self.head_of_row(row + 1) } else { 0 }]
        clippy::disallowed_methods,
        else {
        false
        false
        false
        false
        for (k, &part) in args.iter().enumerate().take(shown) {
        for k in 0..if key == Key::Any || down == 0 {
        for k in 0..PARTS {
        found
        if !is_type && v.waits() {
        if key == Key::Stuck && depth >= OWN {
        if laid != Some(true) {
        if let Some(&known) = self.keys.of_items.get(&(g, held)) {
        if let Some(&known) = self.keys.of_types.get(&ty) {
        if own & !SIZE != it.key || own <= SIZE {
        if self.lay_rows_of_a_text(end, DOWN) && !self.shows_nothing(narrow(at)) {
        if self.may_yet_compute(head) { 0 } else { head }
        if self.may_yet_compute(head) { 0 } else { head }
        if self.may_yet_compute(own) {
        if x & !SIZE != y & !SIZE || x <= SIZE {
        let (at, (head, args)) = (self.keys.rows.len(), spine(self.m.terms, t));
        let (at, (key, form)) = (self.keys.rows.len(), self.key_at(v, is_type));
        let (at, mut end) = (self.keys.rows.len(), self.m.type_text(d));
        let (depth, form, mut next) = (it.depth, it.form, row + 1);
        let (end, depth) = self.end_of(ty, true)?;
        let (id, sort) = ((head >> 32) as u32, (head >> 12) as u32 % (1 << 20));
        let (Kernel::Def(d) | Kernel::Sealed(d) | Kernel::Field(d)) = self.looks.row(g).kernel
        let (key, params, indices) = match self.m.node(head) {
        let (key, parts) = (key.word(), [0; PARTS]);
        let (mut key, form) = self.key_at(v, is_type);
        let (mut p, mut q) = (a + 1, b + 1);
        let (mut work, mut seen) = (vec![((end, own), (goal, depth), true)], Set::default());
        let (own, it) = (self.keys.rows[row as usize], &self.keys.seen[seen as usize]);
        let (tag, a, b) = match self {
        let [from, to] = of_item(self, |el| el.m, (KEYS, d, held), find)?;
        let [x, y] = [a, b].map(|row| self.keys.rows[row as usize]);
        let at = self.keys.rows.len();
        let at = self.keys.rows.len();
        let d = (head >> 32) as u32;
        let d = (word >> 32) as u32;
        let d = self.m.def_id(d);
        let data = || self.m.outer_id(id).1;
        let def = || (Key::Def(d).word() == head).then(|| Kernel::Def(self.m.outer_id(d).1));
        let find = |el: &mut Self, held| {
        let found = narrow(self.keys.rows.len());
        let found = self.rows_of(ty, false);
        let head = self.keys.rows[row as usize] & !SIZE;
        let head = self.keys.seen[seen as usize].key;
        let key = if key == Key::Stuck { Key::Any } else { key };
        let laid = antt_values::view::within(self, |el| el.m, WORK, lay);
        let lay = |el: &mut Self| {
        let m = &mut *self.m;
        let mut depth = OWN;
        let mut end = at + 1;
        let mut end = at + 1;
        let mut work = Vec::from_iter(self.end_of(ty, false).map(|it| it.0));
        let parts = self.keys.rows[row as usize] & SIZE > 1;
        let shown = if key == Key::Any || down == 0 || args.len() < params.len() + indices {
        let Some((end, own)) = self.end_of(ty, false) else {
        let v = self.m.force(v);
        let v = self.m.force(v);
        let v = self.m.open(v);
        let whole = self.head_of_row(row);
        loop {
        match Key::Data(id, sort).word() == head {
        match self.end_of(ty, true) {
        match self.key_of_value(v) {
        match self.m.view(v) {
        narrow(at)
        narrow(self.keys.rows.len() - rows.len())
        reason = "bindings are in the key of the session"
        self.class_of(head).or_else(def)
        self.keys.of_items.insert((g, held), found);
        self.keys.of_types.insert(ty, found);
        self.keys.rows.extend(rows);
        self.keys.rows.push(key.word());
        self.keys.rows.push(key.word());
        self.keys.rows.split_off(at)
        self.keys.rows.truncate(at);
        self.keys.rows.truncate(end);
        self.keys.rows.truncate(end);
        self.keys.rows[at] |= (end - at) as u64;
        self.keys.rows[at] |= (end - at) as u64;
        self.keys.rows[row as usize] <= SIZE
        self.keys.seen.len() as u32 - 1
        self.m.meter.probe();
        self.m.meter.probe();
        self.m.meter.probe();
        self.m.meter.probe();
        self.rows.clear();
        self.seen.clear();
        Some(found)
        Some(match m.view(form) {
        Some(self.see(depth, end, true))
        State {
        true
        u64::from(a) << 32 | u64::from(b % (1 << 20)) << 12 | tag << 8
        while let Node::Pi(dom, cod) = self.m.node(end)
        while let Some((a, b, is_type)) = work.pop() {
        while let Some(v) = work.pop() {
        while p < a + (x & SIZE) as u32 && q < b + (y & SIZE) as u32 {
        word & !SIZE == Key::Def(d).word() && self.m.lacks_its_body(DefId(d))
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
        }
        }
        }
        }
        }
        }
        } else {
        } else {
        } {
        })
        });
        };
        };
        };
        };
        };
        };
        };
    #[expect(
    )]
    /// 0: any goal may meet it.
    /// a definition that does not unfold, a variable, another stuck value
    /// A goal, whose variables lie below `depth`, or a part of one.
    /// and is not to be read behind those (`cube`).
    /// Equal keys have equal words, and `Any` has 0; the lowest byte is free.
    /// Of a goal; 0: any candidate may meet it.
    /// of candidates, each value before its parts: its key, and how many rows it takes with them
    /// of goals, as far as they have been looked into
    /// Of the whole and of its first part.
    /// Of what a candidate of this type gives at all its arguments.
    /// Part `k` of a head form, on which two equal ones agree: whether it is a type, and the first free level there.
    /// Somewhere the goal shows another head than the candidate.
    /// Somewhere the two show other heads.
    /// Somewhere, however far in, the goal shows another head than what a candidate of this type gives.
    /// The end of a candidate's type, to be read like a goal.
    /// The first row of the keys of a variable's type.
    /// The head is a definition whose holes are not filled. It is asked where keys are compared, so that no kept key rests on it.
    /// The keys of a marked definition.
    /// The record or data type that a head names.
    /// The same of a part of a candidate's type, whatever that costs.
    /// The same with nothing run. False: the text does not show all heads.
    /// The same, or the definition.
    /// their places in the list; 0: not looked at
    /// What a candidate of this type gives at variables of its own, and the first free level. None: it binds a dimension or a face,
    /// What a function of this type gives is stuck on one of its arguments.
    /// With the head form. What is no type shows no head.
    Any,
    Data(u32, u32),
    Def(u32),
    depth: u32,
    fn end_of(&mut self, mut ty: Val, cube: bool) -> Option<(Val, u32)> {
    fn lay_rows(&mut self, depth: u32, v: Val, is_type: bool, down: u32) {
    fn lay_rows_of_a_text(&mut self, t: Tm, down: u32) -> bool {
    fn may_yet_compute(&mut self, word: u64) -> bool {
    fn part_shown(&mut self, depth: u32, form: Val, k: usize) -> Option<(Val, bool, u32)> {
    fn rows_of(&mut self, ty: Val, cube: bool) -> u32 {
    form: Val,
    Former(u8, u32),
    key: u64,
    of_items: Map<(Item, Held), u32>,
    of_types: Map<Val, u32>,
    parts: [u32; PARTS],
    pub fn again(mut self) -> State {
    pub fn all_keys(&mut self, ty: Val) -> Vec<u64> {
    pub fn apart(&mut self, row: u32, seen: u32) -> bool {
    pub fn class_of(&self, head: u64) -> Option<Kernel> {
    pub fn ends_in_an_argument(&mut self, ty: Val) -> bool {
    pub fn head_of_row(&mut self, row: u32) -> u64 {
    pub fn head_seen(&mut self, seen: u32) -> u64 {
    pub fn heads(&mut self, row: u32) -> [u64; 2] {
    pub fn item_of(&self, head: u64) -> Option<Kernel> {
    pub fn key_at(&mut self, v: Val, is_type: bool) -> (Key, Val) {
    pub fn key_of_value(&mut self, v: Val) -> Key {
    pub fn keys_of_item(&mut self, g: Item, held: Held) -> Option<u32> {
    pub fn keys_of_type(&mut self, ty: Val) -> u32 {
    pub fn lay_these(&mut self, rows: &[u64]) -> u32 {
    pub fn refutes(&mut self, depth: u32, goal: Val, ty: Val) -> bool {
    pub fn rows_apart(&mut self, a: u32, b: u32) -> bool {
    pub fn see(&mut self, depth: u32, v: Val, is_type: bool) -> u32 {
    pub fn see_the_end(&mut self, ty: Val) -> Option<u32> {
    pub fn shows_nothing(&self, row: u32) -> bool {
    pub fn word(self) -> u64 {
    Record(u32),
    rows: Vec<u64>,
    seen: Vec<Seen>,
    Stuck,
    Var(u32),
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
    }
    }
    }
    }
#[derive(Clone, Copy, PartialEq)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The heads that a type shows, by which a look-up tells a candidate from its goal before a blank is made (s4 §4.11a).
/// From this level on lie a candidate's own variables, which stand for anything.
/// So many parts of a value are looked at, so far down, with so much work for one candidate.
/// What a value is headed by.
const DOWN: u32 = 3;
const PARTS: usize = 4;
const SIZE: u64 = 255;
const WORK: u64 = 1 << 14;
impl El<'_, '_> {
impl Key {
impl State {
pub const OWN: u32 = 1 << 22;
pub enum Key {
pub struct State {
struct Seen {
use antt_tree::ids::Sort;
use antt_tree::Item;
use antt_tree::rows::Kernel;
use antt_values::data::spine;
use antt_values::hash::{Map, Set};
use antt_values::kept::{KEYS, of_item};
use antt_values::{DefId, Held, Kind, Lenv, Levels, Node, Tm, Val, View, narrow};
use crate::drive::emptied;
use crate::El;
}
}
}
}
}
}
