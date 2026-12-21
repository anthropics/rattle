// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Terms compared: node by node, up to the names of binders, and by the order toward which `simp` permutes.
//! Proofs are written for what that order leaves, so it goes by sizes, places and texts alone: no address, hash or order of loading enters it.
//! Terms are graphs and may be deep, so nothing here is recursive.

use super::Written;
use crate::tc::Tc;
use antt_tree::ids;
use antt_tree::rows::Kernel;
use antt_values::term::Terms;
use antt_values::{ConId, DataId, Level, Node, Set, Tm, tag};
use std::cmp::Ordering;
use std::rc::Rc;

/// A result for `t`, worked out from the leaves up, once for each node: `note` is given a node with its children's results
/// and stores the node's own, where `known` has to find it.
pub(super) fn upward<S, T: Copy>(
    s: &mut S,
    (terms, t): (&Terms, Tm),
    known: impl Fn(&S, Tm) -> Option<T>,
    mut note: impl FnMut(&mut S, Tm, &[T]),
) -> T {
    let (mut todo, mut kids) = (vec![t], Vec::new());
    while let Some(&t) = todo.last() {
        let before = todo.len();
        if known(s, t).is_none() {
            kids.clear();
            for &kid in terms.children(t) {
                match known(s, kid) {
                    Some(it) => kids.push(it),
                    None => todo.push(kid),
                }
            }
            if todo.len() > before {
                continue;
            }
            note(s, t, &kids);
        }
        todo.pop();
    }
    known(s, t).expect("noted")
}

/// The children of `t`, each with the number of variables that `t` binds over it. An application is split at its last argument: `f a b` into `f a` and `b`.
pub fn parts(tc: &mut Tc, t: Tm) -> Vec<(Tm, u32)> {
    match tc.m.node(t) {
        Node::App(f, [before @ .., last]) => vec![(tc.app(f, before), 0), (*last, 0)],
        _ => tc.m.terms.kids(t).collect(),
    }
}

/// Whether `a` and `b` are the same but for their children and the names that they bind: one tag, as many children, and the same constructor,
/// labels, number of dimensions or operation. A blank, and a leaf that has none of these, has to be one node, but for equal literals.
pub fn same_node(tc: &Tc, a: Tm, b: Tm) -> bool {
    let terms = tc.m.terms;
    let ([x, y], kids) = ([a, b].map(|t| terms.node(t)), terms.children(a).len());
    a == b
        || same_literal(x, y)
        || terms.tag(a) == terms.tag(b)
            && kids == terms.children(b).len()
            && match (x, y) {
                (Node::Blank(_), _) => false,
                (Node::Con(c, _), Node::Con(d, _)) => c == d,
                (Node::Rec(l, _), Node::Rec(m, _)) | (Node::RecTy(l, _), Node::RecTy(m, _)) => {
                    l == m
                }
                (Node::Proj(_, l), Node::Proj(_, m)) => l == m,
                (Node::Ext(n, ..), Node::Ext(m, ..)) => n == m,
                (Node::Moved(..) | Node::Prim(..), _) => terms.alike_but_children(a, b),
                _ => kids > 0,
            }
}

/// Literals are compared by kind and value, since the store may hold one of them twice.
pub fn same_literal(a: Node, b: Node) -> bool {
    match (a, b) {
        (Node::Nat(m), Node::Nat(n)) => m == n,
        (Node::Big(m), Node::Big(n)) => m == n,
        (Node::Char(c), Node::Char(d)) => c == d,
        (Node::Str(s), Node::Str(t)) => s == t,
        _ => false,
    }
}

impl Tc<'_, '_> {
    /// `t` without the names of its binders. Terms that are alike so become one node, unless they hold two nodes of one literal.
    pub fn unnamed(&mut self, t: Tm) -> Tm {
        let root = (self.m.terms, t);
        upward(
            self,
            root,
            |tc, t| tc.normals.unnamed.get(&t).copied(),
            |tc, t, kids| {
                let mut new = t;
                // (a node without names is made anew too: one that was loaded is not found by its parts)
                if !kids.is_empty() {
                    tc.m.deeper();
                    new = tc.m.out().remake(t, kids);
                    match tc.m.node(new) {
                        Node::Blank(_) => {}
                        node => new = tc.mk(node),
                    }
                }
                tc.m.holds_beside(2 * size_of::<(Tm, Tm)>());
                tc.normals.unnamed.insert(t, new);
            },
        )
    }
}

/// The kind of a node, by its tag from 0 up. Kinds are ordered as these texts, not as the tags.
const KINDS: [&str; 50] = [
    "Var", "Def", "Let", "The", "Type", "Pi", "Lam", "App", "RecTy", "Rec", "Proj", "DataTy",
    "Con", "Elim", "PathCon", "RecordTy", "IType", "I0", "I1", "CofType", "CofEq", "CofAnd",
    "CofOr", "CofTop", "CofBot", "PrfType", "Prf", "Bind", "ILam", "CLam", "LamP", "Ext",
    "ExtBody", "ExtLam", "ExtApp", "SubTy", "InS", "OutS", "Sys", "Coe", "FCoe", "TCoe", "HCom",
    "V", "VIn", "VProj", "Box", "Cap", "Lit", "CofSym",
];

/// A blank and a definition of the declaration in hand are of the kind `Meta`. The tags past the table count as `Lit`.
fn kind(tc: &Tc, t: Tm) -> &'static str {
    match tc.m.node(t) {
        Node::Blank(_) => "Meta",
        Node::Def(d, _) if tc.locals.contains(&d) => "Meta",
        _ => {
            KINDS[usize::from(
                Some(tc.m.terms.tag(t))
                    .filter(|&it| it <= tag::COFSYM)
                    .unwrap_or(tag::LIT),
            )]
        }
    }
}

/// A whole name with its library last, so that the library decides only between namesakes.
fn turned(whole: &str) -> String {
    match whole.split_once('.') {
        Some((library, rest)) => format!("{rest} {library}"),
        None => whole.into(),
    }
}

/// The whole name of a sort. A later sort of a block has its own bare name in the first one's module, or without a row the first one's name and its number.
fn sort_name(tc: &Tc, d: DataId, sort: u32) -> String {
    let (first, data) = (tc.name_of(d.0), tc.m.outer_id(d.0).1);
    if sort == 0 {
        return first.into();
    }
    let Some(row) = tc.looks.row_of(Kernel::Sort(ids::Sort { data, sort })) else {
        return format!("{first} {sort}");
    };
    let bare = |it: &str| it.rsplit('.').next().unwrap_or(it).len();
    let own = &tc.looks.row(row).name;
    let (module, own) = (
        &first[..first.len() - bare(first)],
        &own[own.len() - bare(own)..],
    );
    format!("{module}{own}")
}
