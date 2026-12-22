










                    None
                    return None;
                    Some(b.0)
                .map(|it| (it.0, it.1, it.2.ok().and_then(calls))),
                all.extend(found.extract_if(.., |it| it.2.ok() == inside));
                at,
                break;
                continue;
                continue;
                continue;
                continue;
                cx = self.assume(cx, clause, [0, 1, 0]);
                Err(b) => open.push(On::Blank(b)),
                found: None,
                head = Some(it);
                if let On::Blank(b) = it {
                let [clause] = self.branches(face)[..] else {
                let face = self.eval(cx, face);
                name: self.m.text_of(name),
                None => Reread::Read(same),
                None => self.bind(cx, called, ty).0,
                Ok(t) => self.all_open(t, &mut open),
                open: open.into_iter().filter_map(blank).collect(),
                self.origin(b).what
                Some(others) => Reread::Open(others, false),
                Some(value) => self.define(cx, called, ty, value),
                within: head.is_some_and(|t| !matches!(self.m.node(t), Node::Blank(_))),
                work.extend(xs.iter().zip(ys).map(|(&x, &y)| (x, y, inside)));
                }
                } else {
                };
            all.into_iter()
            all.push((self.origin(b).at, Name(name.0), t.ok_or(b)));
            assert!(no.kind() != Kind::Internal, "{}", no.code());
            at,
            cx = match value.map(|it| self.later(cx, it)) {
            else {
            found,
            if a == b || !seen.insert((a, b, inside)) {
            if self.m.is_given_up(b) {
            LeftOut {
            let (BlankOrigin::Implicit { binder, .. } | BlankOrigin::Field { field: binder, .. }) =
            let (called, ty) = (Called::Var(Var::new(l as usize)), self.eval(cx, ty));
            let (mut open, mut head) = (Vec::new(), found.ok());
            let [a, b] = [read, there.printed].map(|t| el.eval(cx, t));
            let [xs, ys] = [a, b].map(|t| terms.children(t));
            let blank = |it| {
            let inside = inside.or(found.iter().any(|it| it.2 == Ok(a)).then_some(a));
            let others = (!same).then(|| el.found_otherwise(read, there.printed));
            let same = el.m.conv_ty(cx.depth() as usize, a, b);
            let Some(&(ty, value)) = there.entries.get(l as usize) else {
            let t = (!self.is_open(b)).then(|| self.m.own_term(b).tm);
            let Thing::Implicit(name) = binder else {
            match found {
            match others.filter(|it| !it.is_empty()) {
            name: self.m.text_of(name),
            open: vec![k],
            Reread::Open(el.left_out(), true)
            Reread::Open(el.wanted(lacks.into_iter().filter_map(named)), false)
            unreachable!("a signature")
            while let Some(&(face, _)) = faces.next_if(|it| it.1 == l) {
            while let Some(Node::Lam(_, it) | Node::App(it, _)) = head.map(|t| self.m.node(t)) {
            within: false,
            {
            }
            }
            }
            }
            }
            }
            }
            } else if inside.is_some() && !(terms.alike_but_children(a, b) && xs.len() == ys.len())
            } else if terms.tag(a) == terms.tag(b) {
            };
            };
            };
            };
            };
        && let Matter::ImplicitRequired(InstanceIsNotFilled { binder, .. }) = no.matter
        )
        // (it may be pasted where a text goes on)
        _ => None,
        _ if !lacks.is_empty() => {
        advice: true,
        all.into_iter().map(each).collect()
        all.zip(0..).map(each).collect()
        allow_holes: false,
        ask: Ask::Whole,
        asked: Default::default(),
        bytes: 0,
        Err(no) => {
        Err(no) if no.is_declined() || no.kind() == Kind::DependsOnUnadmitted => Reread::Untold,
        floor: 0,
        for b in (0..self.m.blanks_made()[0]).map(BlankId) {
        for l in 0.. {
        hovers: true,
        lacks.push((no.at, binder));
        let (empty, mut faces) = (self.empty_cx(), there.faces.iter().peekable());
        let (mut found, terms) = (self.omitted_in_calls(false), self.m.terms);
        let (mut work, mut seen, mut all) = (vec![(read, printed, None)], Set::default(), vec![]);
        let calls = |t| Some(self.m.outer_id(terms.def(terms.head_of(t))?.0.0).1);
        let DeclKind::Function { ty, .. } = self.tree[self.tree.root()].kind else {
        let each = |((at, name, found), k)| LeftOut {
        let each = |(at, name, found): (_, _, Result<Tm, BlankId>)| {
        let mark = self.mark();
        let mut all = self.omitted_in_calls(true);
        let mut cx = self.unfolding(empty, &symbols);
        let read = self.ty(cx, ty, false)?.0.tm;
        let symbols = Vec::from_iter(there.symbols.iter().map(|&p| self.m.symbol_id(p)));
        let whole = self.nothing_open() && self.nothing_waits();
        Ok(None) => Reread::Open(el.left_out(), false),
        Ok(Some(read)) => {
        Ok(whole.then(|| self.m.zonk(cx.k, read)))
        probe: None,
        return Reread::Untold;
        self.horizon(mark, Ends::TheText)?;
        self.levels_hold(mark)?;
        self.wanted(
        Some((there.matched.iter()).fold(cx, |cx, &l| self.is_taken_apart(cx, l)))
        steps: u64::MAX,
        Thing::Instance(name) => Some((at, Name(name.0), None)),
        while let Some((a, b, inside)) = work.pop() {
        }
        }
        }
        }
        }
        }
        };
        };
        };
    (el.wording, el.sketch) = (true, true);
    /// `true`: the reading ended at a refusal
    /// each is assumed after so many entries
    /// how many entries are the blocks' parameters
    /// Instances that have to be written, each as if for a blank of its own.
    /// None: something is left open.
    /// the application
    /// the definition at the head of an instance that was found in its place
    /// the entries that an `elim` around takes apart
    /// The instances that were looked up where the printed type has another term.
    /// the open blanks in what was found for it, and whether it is more than one of them
    /// the type and the value of each, over those before it
    /// what was printed
    /// whether it is the type that was printed
    el.begin_group();
    el.looked.not_filled = Some(Vec::new());
    el.set_block_parameters((0..there.params as usize).map(Var::new).collect());
    fn found_otherwise(&mut self, read: Tm, printed: Tm) -> Vec<LeftOut> {
    fn left_out(&mut self) -> Vec<LeftOut> {
    fn read_again_in(&mut self, cx: Cx) -> Res<Option<Tm>> {
    fn rebuilt(&mut self, there: &There) -> Option<Cx> {
    fn wanted(&self, all: impl Iterator<Item = (Place, Name, Option<u32>)>) -> Vec<LeftOut> {
    if let Err(no) = &read
    let mode = Mode {
    let mut el = El::new(m, tree, looks, &NoCalls, &mode, Default::default());
    let mut lacks = el.looked.not_filled.take().unwrap_or_default();
    let named = |(at, it)| match it {
    let read = el.read_again_in(cx);
    let Some(cx) = el.rebuilt(there) else {
    looks.passes(antt_tree::looks::Door::Reread);
    match read {
    Open(Vec<LeftOut>, bool),
    pub at: Place,
    pub entries: Vec<(Tm, Option<Tm>)>,
    pub faces: Vec<(Tm, u32)>,
    pub found: Option<u32>,
    pub matched: Vec<u32>,
    pub name: String,
    pub open: Vec<u32>,
    pub params: u32,
    pub printed: Tm,
    pub symbols: Vec<u32>,
    pub within: bool,
    Read(bool),
    Untold,
    {
    }
    }
    }
    }
    }
    }
    }
    };
    };
    };
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A printed type, read again where it was printed, to find which of its implicit arguments have to be written (s7 §7.2).
/// An implicit argument that the text leaves out.
/// Where the text is read. The tree's first variables are the entries, in order, and the text is the type of its root.
impl El<'_, '_> {
pub enum Reread {
pub fn reread(m: &mut Machine, tree: &Tree, looks: &dyn Looks, there: &There) -> Reread {
pub struct LeftOut {
pub struct There {
use antt_tree::finding::ImplicitRequired::InstanceIsNotFilled;
use antt_tree::finding::{BlankOrigin, Kind, Matter, Thing};
use antt_tree::looks::Looks;
use antt_tree::made::{Ask, Mode};
use antt_tree::syntax::{DeclKind, Var};
use antt_tree::{Place, Tree};
use antt_values::hash::Set;
use antt_values::{BlankId, Machine, Name, Node, Tm};
use crate::solver::NoCalls;
use crate::wait::{Ends, On};
use crate::{Called, Cx, El, Res};
}
}
}
}
}
