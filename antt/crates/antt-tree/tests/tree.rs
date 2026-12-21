















                _ => 'h',
                Tm::App(..) => '@',
                Tm::Global(it, _) if it == ITEMS[0] => 'g',
                Tm::Lam(..) => 'λ',
                Tm::Var(_) => 'x',
            at: place(),
            end: next,
            into_calls || !matches!(tree[t], Tm::App(..))
            met.push(match tree[t] {
            name: f,
            start: next - wide,
            });
        .map(|it| tree.add_tm(it, place(), Marks::default()));
        assert_eq!(cut, None);
        assert_eq!(Kind::named(name).map(Kind::name).as_deref(), Some(name));
        assert_eq!(u64::take(&mut &bytes(&n)[..]), Some(n));
        at: place(),
        at: place(),
        axiom: false,
        blocks: vec![block(0, 1, 2), block(1, 0, 1)],
        body,
        bounds: List::EMPTY,
        determined: Vec::new(),
        file: 1,
        instance: false,
        instance: false,
        instance: true,
        kernel: Kernel::Def(1),
        kind: antt_tree::rows::Kind::Def,
        kind: ArgKind::Explicit(it),
        kind: DeclKind::Function { ty, clauses },
        lends: Vec::new(),
        let cut = <(Vec<Option<Implicit>>, Kernel)>::take(&mut &all[..len]);
        let mut met = Vec::new();
        level_bounds: Vec::new(),
        level_names: Vec::new(),
        levels,
        levels: List::EMPTY,
        met.push(t);
        name: "f".into(),
        name: "ℓ".into(),
        name: Label {
        name: x,
        next += wide;
        number,
        origin: Origin::Written,
        origin: Origin::Written,
        params,
        pats: None,
        pattern: false,
        Place {
        private: false,
        private: true,
        sealing: Default::default(),
        set: Vec::new(),
        slot: 0,
        slots: 0,
        String::from_iter(met)
        telescope: Vec::new(),
        tree.kids(t, |kid| assert!(met.contains(&kid)));
        tree.walk(body, |t| {
        unfoldable: false,
        upto: place(),
        wheres: List::EMPTY,
        }
        });
        },
    (tree, body)
    (w.bytes, w.cited)
    Arg, ArgKind, Clause, Decl, DeclKind, Label, LamBinder, List, Marks, Origin, Passes, Tm, TmId,
    assert!(!from("Data.") && !from("Data.Natural.") && !from(""));
    assert!((0..all.len()).all(|len| Tree::take(&mut &all[..len]).is_none()));
    assert!(at_home("add", "add", "") && !at_home("add", "add", "Data."));
    assert!(from("Data.Nat.") && from("Data.Nat.Laws."));
    assert!(r.is_empty());
    assert_eq!((first.1, other.1), (ITEMS.into(), vec![Item(1), Item(2)]));
    assert_eq!(back.at(body), tree.at(body));
    assert_eq!(bytes(&back), all);
    assert_eq!(bytes(&tree), before);
    assert_eq!(Bytes::take(&mut &all[..]), Some(it));
    assert_eq!(first.0, other.0);
    assert_eq!(Kernel::take(&mut &[99][..]), None);
    assert_eq!(key(&here, None), key(&moved, None));
    assert_eq!(key(&here, None), key(&wider, None));
    assert_eq!(key(&here, Some(0)), key(&moved, Some(500)));
    assert_eq!(Kind::named("Mismatch"), None);
    assert_eq!(Kind::named("TypeMismatch"), Some(Kind::TypeMismatch));
    assert_eq!(met(false), "λ@");
    assert_eq!(met(true), "λ@gxhg");
    assert_eq!(met.len(), tree.tms());
    assert_eq!(row.shared_with(&apart), Some((1, 2)));
    assert_eq!(row.shared_with(&apart[1..]), None);
    assert_eq!(row.shared_with(&row.blocks), Some((1, 3)));
    assert_eq!(Row::take(&mut &bytes(&row)[..]), Some(row));
    assert_eq!(String::take(&mut &[1, 0xff][..]), None);
    assert_eq!(u32::take(&mut &bytes(&(1u64 << 32))[..]), None);
    assert_eq!(u64::take(&mut &[0x80; 11][..]), None);
    assert_ne!(bytes(&here), bytes(&moved));
    assert_ne!(first.0, one.0);
    assert_ne!(key(&here, Some(0)), key(&wider, Some(0)));
    for len in 0..all.len() {
    for n in [0, 127, 128, u64::from(u32::MAX), u64::MAX] {
    for name in ["TypeMismatch", "MissingCases", "NotKan", "Internal"] {
    it.put(&mut out);
    let (at, marks) = (tree.at(body), tree.marks(body));
    let (before, built) = (bytes(&tree), tree.built());
    let (mut tree, body) = sample(0, 1, ITEMS);
    let (mut tree, body) = sample(40, 3, ITEMS);
    let (mut tree, mut next) = (Tree::default(), from);
    let (tree, body) = sample(0, 1, ITEMS);
    let (tree, body) = sample(40, 3, ITEMS);
    let [f, x] = ["f", "x"].map(|it| tree.add_name(it));
    let [first, other, one] = [first, other, one].map(|it| key(&sample(0, 1, it).0, None));
    let [first, other, one] = [ITEMS, [Item(1), Item(2)], [Item(1); 2]];
    let [here, moved, wider] = [(0, 3), (500, 3), (0, 4)].map(|it| sample(it.0, it.1, ITEMS).0);
    let [ty, head, a, b, c] = [Tm::Blank, global(g), Tm::Var(x), global(h), global(g)]
    let all = bytes(&it);
    let all = bytes(&tree);
    let apart = [block(0, 1, 2), block(2, 0, 5), block(1, 0, 1)];
    let args = tree.add_list([a, b, c].map(|it| Arg {
    let back = Tree::take(r).expect("a tree");
    let binders = tree.add_list([LamBinder::Var(x)]);
    let block = |number, levels, params| Block {
    let body = tree.add_tm(Tm::Lam(binders, call), place(), Marks::default());
    let call = tree.add_tm(Tm::App(head, args), place(), Marks::default());
    let clauses = tree.add_list([Clause {
    let early = tree.add_tm(Tm::Blank, at, marks);
    let from = |prefix| at_home("Data.Nat.add", "add", prefix);
    let global = |it| Tm::Global(it, Passes::default());
    let implicit = Implicit {
    let it = (vec![Some(implicit), None], Kernel::Sealed(300));
    let late = tree.add_tm(Tm::InS(body), at, marks);
    let met = |into_calls: bool| {
    let mut met = Vec::new();
    let mut out = Vec::new();
    let mut place = || {
    let mut w = Keyed::default();
    let name = tree.add_name("more");
    let r = &mut &all[..];
    let row = Row {
    let x = tree.add_var(VarInfo {
    out
    tree.add_decl(Decl {
    tree.add_list([body, body]);
    tree.add_tm(Tm::Numeral(name), Place::default(), Marks::default());
    tree.back_to(&built);
    tree.key(&mut w);
    tree.parts_first(|t| {
    tree.set_tm(early, Tm::OutS(late), at, marks);
    VarInfo,
    w.from = from;
    }
    }
    }
    }));
    });
    });
    });
    };
    };
    };
    };
    };
    }]);
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Trees as a host builds them: their bytes, their keys, and the order of a walk.
/// f : _; f = λ x → g x h g, from byte `from` on, with so many bytes to a node; and the body.
const ITEMS: [Item; 2] = [Item(900), Item(5)];
fn a_key_leaves_places_out_or_counts_them_from_the_start() {
fn a_key_numbers_items_as_they_are_cited() {
fn a_kind_is_found_by_its_name() {
fn a_tree_comes_back_from_its_bytes() {
fn a_tree_goes_back_to_how_far_it_was_built() {
fn a_use_shares_the_outermost_blocks_that_it_has_in_common_with_the_item() {
fn a_walk_meets_a_term_before_its_parts_in_the_order_of_the_text() {
fn bytes(it: &impl Bytes) -> Vec<u8> {
fn home_is_the_module_that_declares_an_item_and_those_below_it() {
fn key(tree: &Tree, from: Option<u32>) -> (Vec<u8>, Vec<Item>) {
fn parts_come_first_whatever_their_numbers() {
fn sample(from: u32, wide: u32, [g, h]: [Item; 2]) -> (Tree, TmId) {
fn values_come_back_and_bytes_that_end_early_are_none() {
use antt_tree::bytes::{Bytes, Keyed};
use antt_tree::finding::Kind;
use antt_tree::looks::at_home;
use antt_tree::rows::{Block, Implicit, Kernel, Row};
use antt_tree::syntax::{
use antt_tree::{Item, Place, Tree};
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
