












                            all.push([self.el.mk(Node::Proj(was, label)), part]);
                        for (&label, &part) in self.el.m.terms.labels(labels).iter().zip(parts) {
                        }
                    if let Node::Rec(labels, parts) = self.el.m.node(now) {
                    it.pairs = j.as_calls(at.cx[1], &at.nodes, of, &it.hypotheses, most);
                    let (of, most) = ((it.function, &at.block[..]), (MOST_PARTS, true));
                    let bare = (self.kind(held) == Some(Kind::Var)).then(|| self.el.m.aux(held));
                    let held = row.held.as_held().0.val;
                    let row = label.row(*columns.next().expect("one is left"));
                    next += 1;
                    row.own.map(|x| self.bound(x).level).or(bare)
                    }
                &hypotheses,
                (_, true) => {
                (BinderKind::Implicit | BinderKind::Instance, _) => None,
                (function, &block),
                (MOST_PARTS, true),
                (tree[clauses].iter()).any(|c| c.at.start <= at.start && at.end <= c.at.end)
                (x, Named::Level(l)) if x == var && l >= lets => Some(l),
                .collect(),
                .map(|(at, x)| (level(self, x), *at))
                // (a projection is the component)
                _ => continue,
                _ => None,
                _ => return None,
                _ => unreachable!("of a leaf"),
                all.push([it.val, now].map(|v| self.el.quote(cx, v)));
                cx,
                let index = cx.index(**l);
                let mut next = all.len();
                let now = trail.fold(it.val, |v, rho| self.moved(v, rho));
                let trail = leaf.nodes.label.trail.iter();
                Mark::Calls(it) => {
                Mark::Leaf(it) => it.now = j.what_has_left(at, &it.gone),
                nodes,
                Part::Below => return Some(Some(None)),
                Part::Hypothesis(k) => Part::Field(k),
                self.el.m.terms.mentions(ty, index, index + 1)
                while let Some(&[was, now]) = all.get(next).filter(|_| next < MOST_PARTS) {
                }
                }
                }
            &leaf.nodes.label,
            (j.base, j.own) = (at.base, at.own.clone());
            )
            .collect::<Vec<_>>()
            .filter_map(|l| self.own_at(l))
            .into_iter()
            _ => false,
            all.extend(name.filter(|it| *it != Name(0)).map(|it| (sym(it), is)));
            arguments: None,
            arguments: self.arguments_at(leaf),
            base: self.base,
            blanks: (leaf.blanks.iter().filter(|it| written.contains(&it.0)))
            blanks: Vec::new(),
            block: block.iter().map(|it| it.1).collect(),
            copy_of: (!leaf.covers.is_empty()).then_some(at),
            copy_of: None,
            cx: [self.cx, cx],
            DeclKind::Function { clauses, .. } => {
            function,
            function,
            gone,
            gone: (self.base..lets).filter(|l| !live.contains(l)).collect(),
            hypotheses,
            hypotheses,
            if it.class == antt_values::Binder::Term {
            it => matches!(it, Pat::Blank | Pat::Record { rest: true, .. }),
            let (argument, ty) = label.row(*slot).held.as_held();
            let all = (0..tree.pats()).map(PatId::new).filter(blank);
            let field = match node.telescope.iter().find(|row| row.was == x)?.part {
            let field = self.bound(node.telescope.iter().find(|row| row.part == field)?.was);
            let is = match (kind, kind != BinderKind::Cof && columns.len() > 0) {
            let it = self.bound(x);
            let mut j = Judge::new(el, at.cx[0], &text);
            let name = x.map(|x| self.el.name(self.el.tree[x].name));
            let names = |l: &&u32| {
            let text = Text::aside(Default::default(), at.cx[0]);
            let ty = self.el.quote(cx, ty);
            let ty = self.el.type_as_stated(cx.k, self.bound(x).level);
            let var = super::pats::var(self.el.tree, it.name);
            live: leaf.live.clone(),
            match &mut mark {
            named.extend(gone.iter().filter(names));
            named: named.collect(),
            named: Vec::new(),
            nodes: super::calls::lean(&leaf.nodes, &|_| false),
            now: Vec::new(),
            now: Vec::new(),
            own: [self.base, lets],
            own: [self.base, lets],
            own: self.own.clone(),
            pairs = j.as_calls(
            pairs,
            pairs,
            Pat::Var(x) => tree[x].origin == Origin::Blank,
            Rc::new(all.map(|p| tree.pat_at(p)).collect())
            return cx;
            return cx;
            return cx;
            rows.iter().find_map(|row| match *row {
            self.cx.depth(),
            self.el.m.at_level(cx.k.env, member.level),
            self.holds(leaf.nodes.label.rows.len() * 64 + self.own.len() * 16);
            Some(field.named.then_some(Some(sym(field.name))))
            ty.map(|_| self.el.m.app(call, argument.val))
            unnamed,
            unnamed: Vec::new(),
            unreachable!("a function")
            Vec::from_iter(live.iter().map(|x| self.bound(*x).level)),
            Vec::from_iter(unnamed.map(|x| (level(self, x), self.whose(&leaf.nodes, *x))));
            x = like;
            }
            }
            }
            })
            };
            };
            };
        &mut self,
        (block.members.iter().find(its).cloned()).filter(|_| !self.text.local)
        );
        );
        // (an editor's run takes the steps of the command's)
        all
        at: super::At,
        cx: Cx,
        for &x in &leaf.live {
        for (kind, x) in self.el.written_binders(ty) {
        for x in named
        hypotheses: Vec<u32>,
        if !self.el.tells() {
        if !self.el.tells() {
        if self.el.tells_without_hovers() {
        label.columns.iter().try_fold(f, |call, slot| {
        let (label, f) = (
        let (label, mut all) = (&leaf.nodes.label, Vec::new());
        let (lets, level) = (self.cx.depth(), |j: &Self, x: &X| j.bound(*x).level);
        let (lets, live) = (
        let (mut named, mut all, cx) = (Vec::new(), Vec::new(), leaf.cx[1]);
        let (tree, block) = (self.el.tree, &self.el.serving(self.cx)?.block);
        let (written, live) = (written.clone(), Set::from_iter(live));
        let at = &*self.matches.leaves[at as usize].clone();
        let at = self.text.clauses[leaf.clause.0 as usize].at;
        let blank = |&p: &PatId| match tree[p] {
        let block = self.el.functions_around(self.cx);
        let block = self.el.serving(self.cx)?.block.levels.iter();
        let block = Vec::from_iter(block.map(|it| it.1));
        let calls = Calls {
        let cx = self.el.mark_a_leaf(cx, Mark::Leaf(Box::new(told)), here);
        let DeclKind::Function { ty, .. } = self.el.tree[member.decl].kind else {
        let function = self.member_at(at).filter(|_| !hypotheses.is_empty())?.level;
        let gone = Vec::from_iter((self.base..lets).filter(|l| !live.contains(l)));
        let here = Rc::new(AtALeaf {
        let here = self.el.matches.leaves.len() as u32 - 1;
        let hypotheses = leaf.names.iter().filter(|it| it.hypothesis);
        let hypotheses = Vec::from_iter(told.unnamed.iter().map(|it| it.0));
        let is_named = |l| (rows.iter()).any(|it| it.0.is_some() && it.1.entry(terms) == Some(l));
        let its = |it: &&Member| match tree[it.decl].kind {
        let live = Vec::from_iter(leaf.live.iter().map(|x| level(self, x)));
        let member = self.member_at(at).filter(|_| !hypotheses.is_empty());
        let member = self.member_at(self.text.clauses[leaf.clause.0 as usize].at)?;
        let member = self.member_at(self.text.clauses[leaf.clause.0 as usize].at)?;
        let mut columns = label.columns.iter();
        let mut pairs = Vec::new();
        let named = hypotheses.filter_map(|it| {
        let pairs = Vec::new();
        let rows = Vec::from_iter(self.el.names_of(cx).map(|it| (it.0, it.1)));
        let Some(function) = member.map(|it| it.level) else {
        let terms = self.el.m.terms;
        let told = finding::Leaf {
        let told = finding::Leaf {
        let tree = self.el.tree;
        let unnamed =
        let unnamed = leaf.left_out.iter().filter(|x| !is_named(level(self, x)));
        let written = self.el.matches.blank_patterns.get_or_insert_with(|| {
        mark
        named.dedup();
        named.sort_unstable();
        nodes.list.iter().find_map(|node| {
        nodes: &Nodes<K>,
        self.apart(|j| {
        self.el.mark_a_leaf(cx, Mark::Calls(calls), here)
        self.el.mark_cx(cx, Mark::Leaf(Box::new(told)))
        self.el.matches.leaves.push(here);
        self.el.sketch.then_some(())?;
        self.unless_it_stops(|el| {
        Some(all)
        Some(Calls {
        while let Some(like) = self.bound(x).like {
        {
        }
        }
        }
        }
        }
        }
        }
        })
        })
        });
        });
        });
        });
        });
        })?
        };
        };
        };
        };
        };
        };
        };
    ) -> Option<Calls<Tm>> {
    /// `cx` has the leaf's names.
    /// At an absurd clause.
    /// The function at its arguments as they stand at the leaf, if none is a dimension.
    /// The function in whose clause the place lies.
    /// the match's context, and the one with the leaf's names
    base: u32,
    block: Vec<u32>,
    cx: [Cx; 2],
    fn arguments_at(&mut self, leaf: &Leaf<K>) -> Option<Vec<(Sym, Option<u32>)>> {
    fn member_at(&self, at: super::At) -> Option<Member> {
    fn what_has_left(&mut self, leaf: &AtALeaf, gone: &[u32]) -> Vec<[Tm; 2]> {
    fn whose(&self, nodes: &Nodes<K>, mut x: X) -> Option<Option<Sym>> {
    live: Vec<X>,
    nodes: Nodes<K>,
    own: Vec<Option<X>>,
    pub fn as_a_block_lists_it(&mut self, cx: Cx, live: &[X]) -> Cx {
    pub fn as_a_goal_lists_it(&mut self, cx: Cx, leaf: &Leaf<K>) -> Cx {
    pub fn given_as_calls(
    pub fn own_call(&mut self, cx: Cx, leaf: &Leaf<K>) -> Option<Val> {
    pub fn with_its_terms(&mut self, mut mark: Mark<Tm>, at: u32) -> Mark<Tm> {
    }
    }
    }
    }
    }
    }
    }
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! For display alone: what a leaf's goals list, and each hypothesis as the call whose value it is (matches 20.7a).
/// How many parts of one argument are followed.
/// What it takes to go back to a leaf.
const MOST_PARTS: usize = 64;
impl El<'_, '_> {
impl Judge<'_, '_, '_> {
pub struct AtALeaf {
use antt_matches::sem::{Leaf, Sem};
use antt_matches::state::{Nodes, Part};
use antt_tree::finding::{self, Calls, Mark, Sym};
use antt_tree::syntax::{BinderKind, DeclKind, Origin, Pat, PatId};
use antt_values::hash::Set;
use antt_values::{Kind, Name, Node, Tm, Val};
use crate::told::sym;
use crate::{Cx, El, Named};
use std::rc::Rc;
use super::calls::Member;
use super::drive::Text;
use super::{Judge, K, X};
}
}
}
