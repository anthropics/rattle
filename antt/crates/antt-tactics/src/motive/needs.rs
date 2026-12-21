// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which parts of a goal a search can pass by. A value that converts with the term has every variable of the term's normal form, and computing brings in
//! no variable that a value does not name, but for a path's ends and what a subtype prescribes, which come from types. So a part that lacks one of the
//! term's variables, in itself and, where it applies a path or `out_s`, in its types, holds no occurrence.

use super::Search;
use crate::Tc;
use crate::no::Part;
use crate::walk::Ty;
use antt_values::value::{ATOMS, OPEN};
use antt_values::{
    Cx, DIM, Entry, FIELDS, Kind, Map, Name, Node, Ren, Run, Scope, Set, Tag, Tm, Val, View, data,
    tag,
};
use std::cell::RefCell;
use std::collections::VecDeque;
use std::rc::Rc;

/// The steps allowed for finding a term's variables after the first, or a pattern's one variable.
const A_LOOK: u64 = 1_000;
/// The most variables that are sought. Each has a bit of a mask, from the lowest up.
const MOST: usize = 55;
/// The mask's highest bit: a path is applied or `out_s` is used, so that types may bring variables.
const APPLIES: u64 = 1 << 63;
/// The memory that an entry of a table is counted as.
const BYTES: usize = 40;

/// A variable's level and the fields projected from it, the innermost first. With no fields it is the whole variable.
type Path = (u32, Vec<Name>);

/// The variables that an occurrence has to name. With none, nothing is passed by.
#[derive(Default)]
pub(crate) struct Needs {
    needed: Vec<Path>,
    /// the depth of the root
    root: u32,
    /// Only closed parts are passed by: the root has a variable of the cube, so a face may change the term and take variables from it.
    closed_alone: bool,
    /// for the term and its type under a face: whether it still shows a variable
    shows: Map<(Val, Val), bool>,
    /// variables count whole in the look in hand
    whole: bool,
    /// for looks by fields, and by whole variables
    memos: [Memos; 2],
    /// the memo of `applies`
    texts: Map<Tm, bool>,
}

#[derive(Default)]
struct Memos {
    /// places that name all that is needed, whatever their types
    holding: Set<Val>,
    names: Map<Val, u64>,
    by_types: Map<Val, u64>,
}

/// The needs of the last search, kept for the next one with the same term, type, root, solved blanks and options.
#[derive(Default)]
pub(crate) struct Last(Option<((Val, Val, Cx, u32, [bool; 2]), Rc<RefCell<Needs>>)>);

impl Needs {
    pub(crate) fn of(tc: &mut Tc, search: &Search) -> Rc<RefCell<Needs>> {
        let (root, it) = (search.root, (search.target.a, search.target.ty));
        let how = [search.pattern.is_some(), tc.reads_texts];
        let key = (it.0, it.1, root, tc.m.moves(), how);
        if let Some((_, known)) = (tc.ways.needs.0.as_ref()).filter(|it| it.0 == key) {
            return known.clone();
        }
        let new = Rc::new(RefCell::new(match search.pattern {
            // (if any two elements of an empty type convert, they need not name the same variables)
            _ if !tc.m.reads_empty_types => Needs::default(),
            Some(_) => Needs::of_a_pattern(tc, root, it),
            None => Needs::of_a_term(tc, root, it),
        }));
        tc.ways.needs.0 = Some((key, new.clone()));
        new
    }

    /// The first variable is sought with no bound of its own. The others, unless one is enough, as long as the term writes more, within `A_LOOK` steps.
    fn of_a_term(tc: &mut Tc, root: Cx, it: (Val, Val)) -> Needs {
        let closed_alone = tc.m.cube_levels(root).next().is_some();
        let mut scan = Scan::new(root.depth, it, None);
        scan.up_to_the_first(tc);
        if !(closed_alone || scan.todo.is_empty()) {
            tc.to_spare_work(A_LOOK, |tc| {
                let written = writes(tc, root.depth, it.0, MOST);
                scan.go_on(tc, written);
            });
        }
        Needs {
            needed: scan.found,
            root: root.depth,
            closed_alone,
            ..Needs::default()
        }
    }

    /// One variable at most, and none if the root has a variable of the cube.
    fn of_a_pattern(tc: &mut Tc, root: Cx, it: (Val, Val)) -> Needs {
        let mut scan = Scan::new(root.depth, it, Some(root));
        if tc.m.cube_levels(root).next().is_none() {
            tc.to_spare_work(A_LOOK, |tc| {
                scan.go_on(tc, 1);
            });
        }
        Needs {
            needed: scan.found,
            root: root.depth,
            ..Needs::default()
        }
    }

    /// Whether parts may still be passed by under a face, where the term and its type have become `it`.
    pub(crate) fn stand_under(&mut self, tc: &mut Tc, it: (Val, Val)) -> bool {
        // (over a root with no variable of the cube, a face takes no variable from the term)
        if !self.closed_alone || self.needed.is_empty() {
            return true;
        }
        *self.shows.entry(it).or_insert_with(|| {
            let mut scan = Scan::new(self.root, it, None);
            scan.up_to_the_first(tc);
            !scan.found.is_empty()
        })
    }

    /// False only if no occurrence can lie in `v`. If `v` as it stands may hold one, it is computed up to a folded call and looked at again.
    pub(crate) fn may_hold(&mut self, tc: &mut Tc, v: Val, ty: Ty) -> bool {
        self.whole = false;
        self.looks_at(tc, v, ty)
    }

    fn looks_at(&mut self, tc: &mut Tc, v: Val, ty: Ty) -> bool {
        if self.needed.is_empty() || self.memos().holding.contains(&v) {
            return true;
        }
        if !self.holds(tc, v, ty) {
            return false;
        }
        let now = tc.fold(v);
        let named = self.names(tc, now);
        if self.is_all(named) {
            tc.m.holds_beside(BYTES);
            self.memos().holding.insert(v);
        }
        self.holds(tc, now, ty)
    }

    /// The same for a head with its first frames. Fields are not compared: the frames left out may project others.
    pub(crate) fn may_begin(&mut self, tc: &mut Tc, v: Val) -> bool {
        self.whole = self.needed.iter().any(|it| !it.1.is_empty());
        self.looks_at(tc, v, Ty::Unknown)
    }
}

/// Whether a part of a pattern, read at depth `d`, names a variable of the root outside its blanks.
fn writes_a_variable(tc: &mut Tc, root: Cx, v: Val, d: u32) -> bool {
    let Ok(t) = tc.m.read_back(&Ren::own(root), v, d) else {
        return true;
    };
    let (mut todo, mut seen) = (vec![(t, d - root.depth)], Set::default());
    while let Some((t, under)) = todo.pop() {
        match tc.m.node(t) {
            _ if tc.m.terms.loose(t) <= under || !seen.insert((t, under)) => {}
            Node::Var(_) => return true,
            Node::Blank(_) => {}
            _ => todo.extend(tc.m.terms.kids(t).map(|it| (it.0, under + it.1))),
        }
    }
    false
}

/// Of a stuck part of a pattern: it rests on a variable, or is a constant that is applied and no more. A constant's call may give a
/// constructor, record or path at an instance, and what takes that apart may then drop any variable.
fn stays_stuck(tc: &mut Tc, mut v: Val) -> bool {
    let (mut applied, mut met) = (true, 0_u64);
    while tc.m.is_frame(v) {
        met += 1;
        tc.spend(met.is_multiple_of(8).into());
        applied &= tc.m.kind(v) == Kind::App;
        v = tc.m.force(tc.m.part(v, 0));
    }
    match tc.m.view(v) {
        View::Var(_) => true,
        View::Rigid(..) => applied,
        _ => false,
    }
}

/// How many variables of the root the value writes outside its blanks, up to `many`. No call is unfolded.
fn writes(tc: &mut Tc, root: u32, a: Val, many: usize) -> usize {
    let (mut todo, mut seen, mut found) = (vec![a], Set::default(), 0);
    while let Some(v) = todo.pop().filter(|_| found < many) {
        let v = tc.m.peek(v);
        if v.flags() & OPEN == 0 || !seen.insert(v) {
            continue;
        }
        tc.m.meter.walk(1);
        match tc.m.view(v) {
            View::Var(l) => found += usize::from(l < root),
            View::Blank(..) => {}
            View::Lazy => todo.push(tc.m.open(v)),
            _ if tc.m.kind(v) == Kind::Link => {}
            // (a partial element must not be computed without its face)
            _ if tc.m.kind(v) == Kind::Delay && tc.m.part(v, 0).tag() == Tag::Cell => {
                todo.extend(tc.m.parts(tc.m.part(v, 0)).iter())
            }
            _ => todo.extend(tc.m.parts(v).iter()),
        }
    }
    found
}

/// Reads the term's η-long normal form from the left and collects its variables. It leaves out what conversion may ignore.
struct Scan {
    root: u32,
    /// the root, if it has unknowns: what an instance may drop or make equal is left out too
    pattern: Option<Cx>,
    /// value, type (`NONE` if the value is a type), depth
    todo: VecDeque<(Val, Val, u32)>,
    /// each application or field that η made of a stuck value, with that value; and the stuck values whose spines have been read
    shown: Map<Val, Val>,
    read: Set<Val>,
    seen: Set<Val>,
    /// the memo of `tells`
    told: Map<Val, bool>,
    /// the memo of `names_the_root`
    naming: Map<Val, bool>,
    found: Vec<Path>,
    /// The parts that stand under nothing but binders and records, with the number of the records; and that of the part in hand.
    /// Such records may be the fields of a variable's field, so as many of the last fields do not count.
    records: Map<Val, usize>,
    within: Option<usize>,
}

impl Scan {
    fn new(root: u32, (a, ty): (Val, Val), pattern: Option<Cx>) -> Scan {
        Scan {
            root,
            pattern,
            todo: VecDeque::from([(a, ty, root)]),
            shown: Map::default(),
            read: Set::default(),
            seen: Set::default(),
            told: Map::default(),
            naming: Map::default(),
            found: Vec::new(),
            records: Map::from_iter([(a, 0)]),
            within: None,
        }
    }

    /// If the steps run out here, `tc.doing` tells that the term itself was being read.
    fn up_to_the_first(&mut self, tc: &mut Tc) {
        let rename = |tc: &mut Tc, from, to| match &mut tc.doing {
            Part::Form(name, _) if *name == from => *name = to,
            _ => {}
        };
        rename(tc, "rw", "rw-reading");
        self.go_on(tc, 1);
        rename(tc, "rw-reading", "rw");
    }

    /// Reads on until `enough` variables are found or nothing is left: from the left up to the first, then what lies near the root first,
    /// so that one large part does not use up the look.
    fn go_on(&mut self, tc: &mut Tc, enough: usize) {
        while self.found.len() < enough
            && let Some((v, ty, d)) = match self.found.is_empty() {
                true => self.todo.pop_back(),
                false => self.todo.pop_front(),
            }
        {
            tc.spend(1);
            tc.m.deeper();
            let writes = |tc: &mut Tc, root| !v.meta() || writes_a_variable(tc, root, v, d);
            if v.flags() & OPEN != 0
                && self.seen.insert(v)
                && match self.pattern {
                    Some(root) => writes(tc, root),
                    None => self.names_the_root(tc, v),
                }
            {
                tc.m.holds_beside(BYTES);
                let from = self.todo.len();
                self.one(tc, v, ty, d);
                self.todo.make_contiguous()[from..].reverse();
            }
        }
    }

    /// Whether a variable of the root stands in the value, with solved blanks read through and no call unfolded. The flag of a value that
    /// was made over a blank stays set when the solution is closed, and such a value may be dear to compute.
    fn names_the_root(&mut self, tc: &mut Tc, v: Val) -> bool {
        let (mut way, mut met) = (vec![(Val::NONE, vec![v])], 0_u64);
        while let Some((of, parts)) = way.last_mut() {
            let Some(x) = parts.pop().map(|x| tc.m.peek(x)) else {
                self.naming.insert(*of, false);
                way.pop();
                continue;
            };
            let known = match tc.m.view(x) {
                _ if x.flags() & OPEN == 0 => Some(false),
                View::Var(l) => Some(l < self.root),
                // (a list of entries is held whole)
                _ if tc.m.kind(x) == Kind::Link => Some(true),
                _ => self.naming.get(&x).copied(),
            };
            if known == Some(true) {
                (way.iter().skip(1)).for_each(|it| _ = self.naming.insert(it.0, true));
                return true;
            }
            if known.is_none() {
                met += 1;
                tc.spend(met.is_multiple_of(8).into());
                tc.m.holds_beside(BYTES);
                let opens = matches!(tc.m.view(x), View::Lazy) && (x.meta() || tc.m.was_asked(x));
                let parts = match tc.m.kind(x) {
                    _ if opens => vec![tc.m.open(x)],
                    // (a partial element must not be computed without its face)
                    Kind::Delay if tc.m.part(x, 0).tag() == Tag::Cell => {
                        tc.m.parts(tc.m.part(x, 0)).iter().rev().collect()
                    }
                    _ => tc.m.parts(x).iter().rev().collect(),
                };
                way.push((x, parts));
            }
        }
        false
    }

    /// Whether a blank or a rigid variable stands in this part of a pattern, so that an instance may change its form.
    fn is_unknown(&self, tc: &mut Tc, v: Val) -> bool {
        self.pattern.is_some() && (v.meta() || tc.names_a_rigid(v))
    }

    /// Whether elements of the type differ if they name other variables: so at universes, data types and stuck types (but one that an instance may set computing),
    /// and at functions and records that lead to such a type.
    fn tells(&mut self, tc: &mut Tc, ty: Val, d: u32) -> bool {
        tc.m.meter.probe();
        let m = &mut *tc.m;
        let ty = m.force(ty);
        match m.view(ty) {
            View::Type(_) | View::Data(..) => return true,
            View::Pi(..) | View::RecTy(..) | View::Record(..) => {}
            _ => {
                let moves = |tc: &mut Tc| tc.undetermined(ty) || !stays_stuck(tc, ty);
                return ty.stuck() && !(self.pattern.is_some() && moves(tc));
            }
        }
        if let Some(&known) = self.told.get(&ty) {
            return known;
        }
        tc.spend(1);
        let m = &mut *tc.m;
        m.deeper();
        let is = if ty.tag() == Tag::Pi {
            let dom = m.pi_dom(ty);
            let dom = m.force(dom);
            let (class, x) = m.variable(d, dom);
            class != Entry::Proof && {
                let cod = m.pi_cod(ty, x);
                self.tells(tc, cod, d + 1)
            }
        } else {
            let (mut earlier, count) = (Vec::new(), m.tele(ty, FIELDS).len());
            (0..count).zip(d..).any(|(k, d)| {
                let field = tc.m.entry_type(ty, FIELDS, k, |_, j| earlier[j]);
                earlier.push(tc.m.var(d as usize, field));
                self.tells(tc, field, d)
            })
        };
        self.told.insert(ty, is);
        is
    }

    /// One value at its type: η at functions and records, else its own form.
    fn one(&mut self, tc: &mut Tc, v: Val, ty: Val, d: u32) {
        let ty = tc.m.force(ty);
        self.within = self.records.get(&v).copied();
        let m = &mut *tc.m;
        match m.view(ty) {
            View::Nothing | View::Type(_) => return self.formed(tc, v, Val::NONE, d),
            View::Pi(..) => {
                let dom = m.pi_dom(ty);
                let dom = m.force(dom);
                if let (Entry::Var | Entry::Dim | Entry::Cof, x) = m.variable(d, dom) {
                    let (v, at) = (m.open(v), m.app(v, x));
                    if v.stuck() {
                        m.deeper();
                        self.shown.insert(at, *self.shown.get(&v).unwrap_or(&v));
                    }
                    if let Some(within) = self.within {
                        self.records.insert(at, within);
                    }
                    self.todo.push_back((at, m.pi_cod(ty, x), d + 1));
                }
                return;
            }
            View::RecTy(..) | View::Record(..) => {
                let now = m.force(v);
                if let View::Rec(_, fields) = m.view(now) {
