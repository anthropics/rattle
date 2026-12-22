

















                        (xs, ys) = (parts(tc, a), parts(tc, b));
                        .for_each(|it: &(_, usize)| _ = self.alike.insert(it.0, false));
                        node => new = tc.mk(node),
                        Node::Blank(_) => {}
                        xs.len().cmp(&ys.len())
                    .filter(|&it| it <= tag::COFSYM)
                    .then_with(|| kind(tc, a).cmp(kind(tc, b)))
                    .then_with(|| self.name(tc, a).cmp(&self.name(tc, b))),
                    .then_with(|| {
                    .unwrap_or(tag::LIT),
                    _ => 1,
                    it.1.m.deeper();
                    l == m
                    match tc.m.node(new) {
                    new = tc.m.out().remake(t, kids);
                    Node::App(_, args) => args.len() as u64,
                    Node::Ext(n, ..) => u64::from(n) + 2,
                    None => todo.push(kid),
                    return false;
                    Some(it) => kids.push(it),
                    tc.m.deeper();
                    tc.m.deeper();
                    tc.m.holds_beside(way.len() * 2 * size_of::<(Tm, Tm, bool)>());
                    way.iter()
                    way.push((pair, 0));
                    }
                    })
                (Node::Blank(_), _) => false,
                (Node::Con(c, _), Node::Con(d, _)) => c == d,
                (Node::Ext(n, ..), Node::Ext(m, ..)) => n == m,
                (Node::Moved(..) | Node::Prim(..), _) => terms.alike_but_children(a, b),
                (Node::Proj(_, l), Node::Proj(_, m)) => l == m,
                (Node::Rec(l, _), Node::Rec(m, _)) | (Node::RecTy(l, _), Node::RecTy(m, _)) => {
                (Some(x), Some(y)) => placed(x, above_a).cmp(&placed(y, above_b)),
                (tc.placed.iter().find(|it| it.0 == level)).map_or(level, |it| it.1)
                // (a node without names is made anew too: one that was loaded is not found by its parts)
                _ => (self.size(tc, a).cmp(&self.size(tc, b)))
                _ => kids > 0,
                continue;
                continue;
                if !kids.is_empty() {
                if !kids.is_empty() {
                if !known.unwrap_or_else(|| same_node(tc, a, b)) {
                if known.is_none() && !terms.children(a).is_empty() {
                it.0.sizes.insert(t, all);
                it.1.m.holds_beside(2 * size_of::<(Tm, u64)>());
                let all = kids.iter().fold(own, |n, &it| n.saturating_add(it));
                let known = self.alike.get(&pair).copied();
                let level = depth - 1 - x;
                let mut new = t;
                let own = match it.1.m.node(t) {
                match known(s, kid) {
                return found;
                return true;
                self.alike.insert((*a, *b), true);
                Some(tc.m.terms.tag(t))
                tc.m.holds_beside(2 * size_of::<(Tm, Tm)>());
                tc.m.holds_beside(2 * size_of::<(Tm, Tm, bool)>());
                tc.normals.unnamed.insert(t, new);
                way.pop();
                |(x, y): (&(Tm, u32), &(Tm, u32))| ((x.0, above_a + x.1), (y.0, above_b + y.1));
                }
                }
                }
                }
                }
                }
                };
            && kids == terms.children(b).len()
            && match (x, y) {
            &mut (self, tc),
            )]
            *k += 1;
            for &kid in terms.children(t) {
            if a == b || !seen.insert((a, b)) {
            if found.is_ne() {
            if let Some(pair @ (a, b)) = next.filter(|it| it.0 != it.1) {
            if next.is_none() {
            if todo.len() > before {
            it.into()
            kids.clear();
            KINDS[usize::from(
            let (mut xs, mut ys) = (Vec::new(), Vec::new());
            let below =
            let found = match (tc.m.terms.var(a), tc.m.terms.var(b)) {
            let it = name(tc, t);
            let labels = tc.m.terms.labels(labels).iter();
            let placed = |x: u32, depth: u32| {
            let Some(((a, b), k)) = way.last_mut() else {
            next = (terms.children(*a).get(*k).copied()).zip(terms.children(*b).get(*k).copied());
            note(s, t, &kids);
            root,
            root,
            self,
            tc.m.holds_beside(it.len() + 2 * size_of::<(Tm, Rc<str>)>());
            tc.m.tick();
            todo.extend(xs.iter().zip(&ys).rev().map(below));
            Vec::from_iter(labels.map(|&it| tc.m.text_of(it))).join(" ")
            |it, t, kids| {
            |it, t| it.0.sizes.get(&t).copied(),
            |tc, t, kids| {
            |tc, t| tc.normals.unnamed.get(&t).copied(),
            }
            }
            }
            }
            }
            }
            }
            },
            },
            };
            };
            };
        &first[..first.len() - bare(first)],
        &own[own.len() - bare(own)..],
        (0, _) => format!("α{p}"),
        (_, false) => format!("α{p} + {k}"),
        (_, true) => format!("(α{p} + {k})"),
        (Node::Big(m), Node::Big(n)) => m == n,
        (Node::Char(c), Node::Char(d)) => c == d,
        (Node::Nat(m), Node::Nat(n)) => m == n,
        (Node::Str(s), Node::Str(t)) => s == t,
        )
        )
        // (each side has its own depth: extension types may differ in their dimensions alone)
        // (the pairs that have been entered, each with the number of its next child)
        _ => false,
        _ => String::new(),
        _ => tc.m.terms.kids(t).collect(),
        _ => {
        bytes.truncate(bytes.iter().rposition(|&it| it != 0).map_or(0, |k| k + 1));
        format!("{bytes:?}")
        if known(s, t).is_none() {
        let (mut todo, mut seen) = (vec![((a, depth), (b, depth))], Set::default());
        let (terms, mut way, mut next) = (tc.m.terms, Vec::new(), Some((a, b)));
        let before = todo.len();
        let new = || {
        let root = (self.m.terms, t);
        let root = (tc.m.terms, t);
        loop {
        Node::App(f, [before @ .., last]) => vec![(tc.app(f, before), 0), (*last, 0)],
        Node::Big(digits) => number(digits.iter().flat_map(|it| it.to_le_bytes()).collect()),
        Node::Blank(_) => "Meta",
        Node::Char(c) => format!("{:?}", c.to_string().as_bytes()),
        Node::Con(c, _) | Node::PathCon(c, _) => con_name(tc, c),
        Node::Data(d, sort, _) | Node::Elim(d, sort, ..) => turned(&sort_name(tc, d, sort)),
        Node::Def(d, _) => turned(tc.local_name(d).unwrap_or_else(|| tc.name_of(d.0))),
        Node::Def(d, _) if tc.locals.contains(&d) => "Meta",
        Node::Nat(n) => number(n.to_le_bytes().into()),
        Node::Proj(_, label) => tc.m.text_of(label),
        Node::Rec(labels, _) | Node::RecTy(labels, _) => {
        Node::Record(r, _) => turned(tc.name_of(r.0)),
        Node::Str(text) => format!("{:?}", tc.m.terms.bytes(text)),
        Node::Type(l) => level_text(tc, l),
        None => turned(&format!("{sort} {}", tc.m.con_ref(c).at)),
        None => whole.into(),
        Ordering::Equal
        return first.into();
        return format!("{first} {sort}");
        return own;
        self.names.entry(t).or_insert_with(new).clone()
        Some((library, rest)) => format!("{rest} {library}"),
        Some(row) => turned(&format!("{sort} {}", tc.looks.row(row).name)),
        tc.m.terms.level_constant(l),
        todo.pop();
        upward(
        upward(
        Vec::from_iter(tc.m.terms.level_pairs(l)),
        while let Some(((a, above_a), (b, above_b))) = todo.pop() {
        || same_literal(x, y)
        || terms.tag(a) == terms.tag(b)
        }
        }
        }
        }
        }
        };
    "CofOr", "CofTop", "CofBot", "PrfType", "Prf", "Bind", "ILam", "CLam", "LamP", "Ext",
    "Con", "Elim", "PathCon", "RecordTy", "IType", "I0", "I1", "CofType", "CofEq", "CofAnd",
    "ExtBody", "ExtLam", "ExtApp", "SubTy", "InS", "OutS", "Sys", "Coe", "FCoe", "TCoe", "HCom",
    "V", "VIn", "VProj", "Box", "Cap", "Lit", "CofSym",
    "Var", "Def", "Let", "The", "Type", "Pi", "Lam", "App", "RecTy", "Rec", "Proj", "DataTy",
    (terms, t): (&Terms, Tm),
    );
    );
    /// `t` without the names of its binders. Terms that are alike so become one node, unless they hold two nodes of one literal.
    /// A pair that is met again counts as equal, since a difference would have ended the comparison. Each pair costs a tick.
    /// and an extension type its dimensions and 2. Sums saturate.
    /// Else the first difference decides among size, kind, number of [`parts`] and name, and then among the parts from the left, each pair by this whole rule.
    /// The order on terms under `depth` variables. Of two variables the one bound first is less, by its level or what `Tc::placed` puts for it.
    /// The size of `t` as a tree: the sizes of its children, and 1 for the node itself. In place of that 1 an application counts its arguments,
    /// Whether the terms differ in the names of binders at most: [`same_node`] holds all the way down.
    a == b
    fn name(&mut self, tc: &mut Tc, t: Tm) -> Rc<str> {
    format!("{module}{own}")
    format!("{own} {{{}}}", levels.join(" "))
    if levels.is_empty() {
    if sort == 0 {
    known(s, t).expect("noted")
    known: impl Fn(&S, Tm) -> Option<T>,
    let ([x, y], kids) = ([a, b].map(|t| terms.node(t)), terms.children(a).len());
    let (d, _, con, _) = tc.m.con_of(c);
    let (first, data) = (tc.name_of(d.0), tc.m.outer_id(d.0).1);
    let (module, own) = (
    let (mut todo, mut kids) = (vec![t], Vec::new());
    let (n, pairs) = (
    let bare = |it: &str| it.rsplit('.').next().unwrap_or(it).len();
    let constant = pairs.iter().all(|it| n > it.1).then(|| n.to_string());
    let levels = (tc.m.terms.levels_at(t)).map_or(&[][..], |ls| tc.m.terms.levels(ls));
    let levels = Vec::from_iter(levels.iter().map(|&l| level_text(tc, l)));
    let number = |mut bytes: Vec<u8>| {
    let own = &tc.looks.row(row).name;
    let own = match tc.m.node(t) {
    let pair = |&(p, k): &(u32, u64)| match (k, several) {
    let several = pairs.len() + usize::from(constant.is_some()) > 1;
    let Some(row) = tc.looks.row_of(Kernel::Sort(ids::Sort { data, sort })) else {
    let sort = sort_name(tc, d, con.sort);
    let terms = tc.m.terms;
    match (a, b) {
    match tc.item_of(c) {
    match tc.m.node(t) {
    match tc.m.node(t) {
    match whole.split_once('.') {
    mut note: impl FnMut(&mut S, Tm, &[T]),
    pub fn alike(&mut self, tc: &mut Tc, a: Tm, b: Tm) -> bool {
    pub fn order(&mut self, tc: &mut Tc, depth: u32, a: Tm, b: Tm) -> Ordering {
    pub fn size(&mut self, tc: &mut Tc, t: Tm) -> u64 {
    pub fn unnamed(&mut self, t: Tm) -> Tm {
    s: &mut S,
    Vec::from_iter(constant.into_iter().chain(pairs.iter().map(pair))).join(" ⊔ ")
    while let Some(&t) = todo.last() {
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
    };
    };
    };
    };
) -> T {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Proofs are written for what that order leaves, so it goes by sizes, places and texts alone: no address, hash or order of loading enters it.
//! Terms are graphs and may be deep, so nothing here is recursive.
//! Terms compared: node by node, up to the names of binders, and by the order toward which `simp` permutes.
/// (of a number the lowest first, with no zeros at the end), the level of a universe, or nothing. The node's levels follow in braces.
/// A blank and a definition of the declaration in hand are of the kind `Meta`. The tags past the table count as `Lit`.
/// A result for `t`, worked out from the leaves up, once for each node: `note` is given a node with its children's results
/// A whole name with its library last, so that the library decides only between namesakes.
/// and stores the node's own, where `known` has to find it.
/// labels, number of dimensions or operation. A blank, and a leaf that has none of these, has to be one node, but for equal literals.
/// Literals are compared by kind and value, since the store may hold one of them twice.
/// The children of `t`, each with the number of variables that `t` binds over it. An application is split at its last argument: `f a b` into `f a` and `b`.
/// The kind of a node, by its tag from 0 up. Kinds are ordered as these texts, not as the tags.
/// The name of the sort, a space and the constructor's (without a row, its number), turned as one text.
/// The parts joined by ` ⊔ `: the constant if it exceeds the offset of every parameter, then each parameter with its offset.
/// The text by which nodes of one size, kind and number of parts are ordered: the turned name of what is referred to, the labels, the bytes of a literal
/// The whole name of a sort. A later sort of a block has its own bare name in the first one's module, or without a row the first one's name and its number.
/// Whether `a` and `b` are the same but for their children and the names that they bind: one tag, as many children, and the same constructor,
];
const KINDS: [&str; 50] = [
fn con_name(tc: &mut Tc, c: ConId) -> String {
fn kind(tc: &Tc, t: Tm) -> &'static str {
fn level_text(tc: &Tc, l: Level) -> String {
fn name(tc: &mut Tc, t: Tm) -> String {
fn sort_name(tc: &Tc, d: DataId, sort: u32) -> String {
fn turned(whole: &str) -> String {
impl Tc<'_, '_> {
impl Written {
pub fn parts(tc: &mut Tc, t: Tm) -> Vec<(Tm, u32)> {
pub fn same_literal(a: Node, b: Node) -> bool {
pub fn same_node(tc: &Tc, a: Tm, b: Tm) -> bool {
pub(super) fn upward<S, T: Copy>(
use antt_tree::ids;
use antt_tree::rows::Kernel;
use antt_values::term::Terms;
use antt_values::{ConId, DataId, Level, Node, Set, Tm, tag};
use crate::tc::Tc;
use std::cmp::Ordering;
use std::rc::Rc;
use super::Written;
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
