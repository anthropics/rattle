// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Trees as a host builds them: their bytes, their keys, and the order of a walk.

use antt_tree::bytes::{Bytes, Keyed};
use antt_tree::finding::Kind;
use antt_tree::looks::at_home;
use antt_tree::rows::{Block, Implicit, Kernel, Row};
use antt_tree::syntax::{
    Arg, ArgKind, Clause, Decl, DeclKind, Label, LamBinder, List, Marks, Origin, Passes, Tm, TmId,
    VarInfo,
};
use antt_tree::{Item, Place, Tree};

/// f : _; f = λ x → g x h g, from byte `from` on, with so many bytes to a node; and the body.
fn sample(from: u32, wide: u32, [g, h]: [Item; 2]) -> (Tree, TmId) {
    let (mut tree, mut next) = (Tree::default(), from);
    let mut place = || {
        next += wide;
        Place {
            start: next - wide,
            end: next,
        }
    };
    let [f, x] = ["f", "x"].map(|it| tree.add_name(it));
    let x = tree.add_var(VarInfo {
        name: x,
        at: place(),
        slot: 0,
        origin: Origin::Written,
        instance: false,
    });
    let global = |it| Tm::Global(it, Passes::default());
    let [ty, head, a, b, c] = [Tm::Blank, global(g), Tm::Var(x), global(h), global(g)]
        .map(|it| tree.add_tm(it, place(), Marks::default()));
    let args = tree.add_list([a, b, c].map(|it| Arg {
        kind: ArgKind::Explicit(it),
        upto: place(),
    }));
    let call = tree.add_tm(Tm::App(head, args), place(), Marks::default());
    let binders = tree.add_list([LamBinder::Var(x)]);
    let body = tree.add_tm(Tm::Lam(binders, call), place(), Marks::default());
    let clauses = tree.add_list([Clause {
        at: place(),
        pats: None,
        wheres: List::EMPTY,
        body,
    }]);
    tree.add_decl(Decl {
        name: Label {
            name: f,
            at: place(),
        },
        origin: Origin::Written,
        kind: DeclKind::Function { ty, clauses },
        private: true,
        sealing: Default::default(),
        levels: List::EMPTY,
        bounds: List::EMPTY,
        slots: 0,
    });
    (tree, body)
}

fn bytes(it: &impl Bytes) -> Vec<u8> {
    let mut out = Vec::new();
    it.put(&mut out);
    out
}

fn key(tree: &Tree, from: Option<u32>) -> (Vec<u8>, Vec<Item>) {
    let mut w = Keyed::default();
    w.from = from;
    tree.key(&mut w);
    (w.bytes, w.cited)
}

const ITEMS: [Item; 2] = [Item(900), Item(5)];

#[test]
fn a_tree_comes_back_from_its_bytes() {
    let (tree, body) = sample(40, 3, ITEMS);
    let all = bytes(&tree);
    let r = &mut &all[..];
    let back = Tree::take(r).expect("a tree");
    assert!(r.is_empty());
    assert_eq!(bytes(&back), all);
    assert_eq!(back.at(body), tree.at(body));
    assert!((0..all.len()).all(|len| Tree::take(&mut &all[..len]).is_none()));
}

#[test]
fn parts_come_first_whatever_their_numbers() {
    let (mut tree, body) = sample(40, 3, ITEMS);
    let (at, marks) = (tree.at(body), tree.marks(body));
    let early = tree.add_tm(Tm::Blank, at, marks);
    let late = tree.add_tm(Tm::InS(body), at, marks);
    tree.set_tm(early, Tm::OutS(late), at, marks);
    let mut met = Vec::new();
    tree.parts_first(|t| {
        tree.kids(t, |kid| assert!(met.contains(&kid)));
        met.push(t);
    });
    assert_eq!(met.len(), tree.tms());
}

#[test]
fn values_come_back_and_bytes_that_end_early_are_none() {
    for n in [0, 127, 128, u64::from(u32::MAX), u64::MAX] {
        assert_eq!(u64::take(&mut &bytes(&n)[..]), Some(n));
    }
    assert_eq!(u32::take(&mut &bytes(&(1u64 << 32))[..]), None);
    assert_eq!(u64::take(&mut &[0x80; 11][..]), None);
