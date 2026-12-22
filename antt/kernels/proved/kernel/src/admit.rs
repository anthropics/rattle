




























                0
                0,
                1
                LIST,
                load::root(&made, ts[0]),
                load::root(&made, ts[1]),
                load::root(&made, ts[ts.len() - 1]),
                m,
            );
            all
            assert!(!is_none(kid(ty, 2)));
            assert!(closed(all));
            at_levels(m, none(), a),
            at_levels(m, none(), b),
            at_levels(m, none(), ty),
            code: Vec::new(),
            definition(m, &made, p.arity, *kind, load::root(&made, *ty), *body)
            derive::data(m, raw)
            derive::record(m, raw)
            draft: none(),
            entry(m, arity, kid(ty, 0), kid(ty, 2), kid(ty, 1))
            entry(m, arity, ty, none(), star)
            entry(m, aux(old), kid(old, 0), load::root(&made, *body), none())
            entry(m, aux(old), kid(old, 0), none(), none())
            given: Vec::new(),
            let all = mk3(
            let old = late(g, p.id);
            let old = late(g, p.id);
            let raw = load::data(m, &made, p.id, p.arity, l, params, sorts, cons);
            let raw = load::record(m, &made, p.id, p.arity, l, params, fields);
            let star = mk0(m, STAR, 0);
            out.push(mk0(m, NAT, k));
            pages,
            return if judgment(m, g, *kind, kid(row, 0), kid(row, 1), kid(row, 2)) {
            return true;
            stage: 0,
            store::forget(&mut m.memo);
            store::forget(&mut m.memo);
            want(advice::cof::is_seal(kid(ty, 1)), INVALID_SEAL);
            want(kind == 4, NO_FRAME);
            want(tag(ty) == SUB, INVALID_SEAL);
            } else {
            };
        );
        0 => entry(m, arity, ty, load::root(made, body), none()),
        1 => entry(m, arity, ty, none(), none()),
        1 => key(DEF, n.a),
        11 | 12 | 13 | 14 => key(DATA, n.a),
        15 => key(RECORD, n.a),
        2 => {
        3 => mk1(m, PRF, 0, ty),
        _ => mentions(m, out, &p.nodes, key(COE, 0)),
        _ => nothing,
        _ => PAIR,
        _ => panic!(),
        _ => {
        assert!(!is_none(below) && aux(below) < aux(it));
        Body::BindOp(x, _) => add_binding(m, s, p, *x, key(APP, p.id), answer),
        Body::BindOp(x, k) => return bind::op(m, g, *x, *k, p.id),
        Body::BindSort(_) | Body::BindOp(_, _) => none(),
        Body::BindSort(x) => add_binding(m, s, p, *x, key(NAT, *x), answer),
        Body::BindSort(x) => return bind::sort(m, g, *x, p.id),
        Body::BuiltIn(_) => no!(NO_FRAME),
        Body::Data(_, _, _, _) => add(m, s, key(DATA, p.id), named, row, heights[0]),
        Body::Data(_, _, _, _) => declare::data(m, g, row),
        Body::Data(_, _, _, _) => mentions(m, out, &p.nodes, key(DATA, p.id)),
        Body::Data(_, _, _, _) => p.id,
        Body::Data(l, params, sorts, cons) => {
        Body::Def(_, _, _, _) => add(m, s, key(DEF, p.id), named, row, heights[0]),
        Body::Def(_, _, _, _) | Body::Gift(_) => judge_entry(m, g, row),
        Body::Def(_, _, _, _) | Body::Gift(_) => {}
        Body::Def(_, kind, ty, body) => {
        Body::Gift(_) | Body::NoGift => give(m, s, p, row, named, heights),
        Body::Gift(body) => {
        Body::Judge(_, _, _) | Body::BuiltIn(_) => panic!(),
        Body::Judge(_, _, ts) => {
        Body::Judge(_, kind, _) => {
        Body::NoGift => {
        Body::NoGift | Body::BuiltIn(_) => {}
        Body::Record(_, _, _) => add(m, s, key(RECORD, p.id), named, row, heights[0]),
        Body::Record(_, _, _) => declare::record(m, g, row),
        Body::Record(l, params, fields) => {
        check::definition(m, g, cx, a, b);
        check::definition(m, g, cx, kid(it, 0), kid(it, 1));
        check::definition(m, g, cx, ty, a);
        check::definition(m, g, cx, ty, b);
        check::element(m, g, opened, kid(it, 0), kid(it, 1));
        check::is_type(m, g, cx, a);
        check::is_type(m, g, cx, b);
        check::is_type(m, g, cx, kid(it, 0));
        check::is_type(m, g, cx, kid(it, 0));
        g: G {
        i += 1;
        i += 1;
        i += 1;
        i += 2;
        id: 0,
        id: p.id,
        if aux(keys[i]) == k {
        if k != own && !has_key(&out, k) {
        knot::conv(m, g, cx, z, x, y)
        knot::conv_ty(m, g, cx, x, y)
        let (x, y) = (at_levels(m, none(), a), at_levels(m, none(), b));
        let (x, y, z) = (
        let below = stored(order, aux(kid(it, i)));
        let held = advice::cof::assume(&mut m.adv, cx, kid(it, 2));
        let k = named(&nodes[i], own);
        let opened = mk0(m, HELD, held);
        lower(m, order, heights[i], heights[i + 1], Vec::new());
        order: Vec::new(),
        out.push(mk0(m, NAT, key(DATA, aux(bound))));
        return 0;
        return;
        row: Packed {
        row: whole,
        shelf: Vec::new(),
        true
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
        },
        },
    (key(DEF, it.id), unpack(&mut m.h, &it.row))
    /// empty, once `g` has it
    /// under an item's key, the LIST of the keys that it names; its aux is a height, above theirs
    0
    above_all(&s.order, it);
    above_all(order, it);
    answer: u64,
    assert!(!is_none(old) && height <= aux(old));
    assert!(!p.trusted && ext < 3 && is_none(stored(&s.g.pages, k)));
    assert!(aux(old) == aux(row) && same(kid(old, 0), kid(row, 0)));
    assert!(closed(ty) && closed(body));
    assert!(is_none(stored(&s.g.pages, k)) && is_none(stored(&s.order, k)));
    assert!(it.row.code.len() != 0);
    assert!(p.id < PAIR);
    assert!(same(unpack(h, ty), kid(row, 0)));
    assert!(same(unpack(h, whole), row));
    assert!(tag(row) == LIST && !is_none(kid(row, 1)));
    commit(m, s, p, stub, 0, named, heights);
    false
    g.draft = none();
    head: T,
    heights: &Vec<u64>,
    heights: &Vec<u64>,
    if !is_none(bound) {
    if is_none(kid(it, 1)) {
    if kind == 0 {
    if p.trusted {
    if tag(it) != LIST {
    it
    let (height, names) = (aux(stored(&s.order, k)), rests_on(m, s, named));
    let (old, k) = (late(&s.g, p.id), key(DEF, p.id));
    let a = unpack(&mut m.h, ty);
    let bound = stored(&s.g.pages, key(NAT, x));
    let cx = cof::outermost(m);
    let cx = cof::outermost(m);
    let it = finish(m, LIST, height, names);
    let it = finish(m, LIST, height, names);
    let it = stored(&g.pages, key(DEF, id));
    let made = load::all(m, g, own_id(p), told, &p.nodes, plan);
    let mut i = 0;
    let mut i = 0;
    let mut i = 0;
    let mut i = 0;
    let mut pages = Vec::new();
    let names = rests_on(m, s, named);
    let old = stored(order, k);
    let out = buffer(m);
    let place = mk0(m, STAR, s.shelf.len() as u64);
    let stub = mk3(m, LIST, aux(head), kid(head, 0), none(), place);
    lower(m, &mut s.order, k, height, names);
    lower_all(m, &mut s.order, heights);
    m: &mut M,
    m: &mut M,
    match &p.body {
    match &p.body {
    match &p.body {
    match kind {
    match n.tag {
    match p.body {
    match p.body {
    match p.body {
    mk1(m, LIST, aux(row), a)
    mk3(m, LIST, arity, ty, body, seal)
    named: Vec<T>,
    named: Vec<T>,
    out
    out
    out = sort_if_bound(m, s, out, 0);
    out = sort_if_bound(m, s, out, 1);
    p: &Part,
    p: &Part,
    pub g: G,
    pub id: u64,
    pub order: Vec<Vec<T>>,
    pub row: Packed,
    pub shelf: Vec<Shelved>,
    push_kids(&mut names, old, 0, len(old));
    row: T,
    s.shelf.push(Shelved {
    s.shelf[place] = Shelved {
    s: &mut Session,
    s: &mut Session,
    Session {
    sort_if_bound(m, s, out, 2)
    store::forget(&mut m.memo);
    store::forget(&mut m.memo);
    store::forget(&mut m.memo);
    store_row(&mut pages, key(COE, 0), kan::texts(m));
    store_row(&mut s.g.pages, k, mk0(m, NAT, answer));
    store_row(&mut s.g.pages, k, row);
    store_row(&mut s.g.pages, k, row);
    store_row(&mut s.g.pages, k, row);
    store_row(&mut s.order, k, it);
    store_row(order, k, it);
    want(aux(kid(it, 2)) == 0, DUPLICATE_DEFINITION);
    want(is_none(kid(it, 1)), DUPLICATE_DEFINITION);
    want(tag(it) == LIST, DUPLICATE_DEFINITION);
    want(tag(kid(it, 2)) == STAR, DUPLICATE_DEFINITION);
    while i < heights.len() {
    while i < keys.len() && i < 64 {
    while i < len(it) {
    while i < nodes.len() {
    whole: Packed,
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
    } else if is_none(kid(it, 2)) {
    } else if kind == 1 {
    } else {
    } else {
    });
    };
#[inline(always)]
) {
) {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A part goes through `prepare`, `judge` and `names` (on any earlier state of the table, beside other parts) and `commit`.
/// `m` is a lasting machine here, in `names` and in `commit`.
/// All that `it` names stands, and lower.
/// Appends the keys of all that the nodes name, but for `own`.
/// Checks the part, unless it comes on trust. The answer is for `commit`; of a judgment it is 1 if the two sides differ.
/// In place of `commit`, with the answer of `packs`: the definition or gift stands, with its entry on the shelf.
/// Puts the answer of `unpacked` in the table, and empties the place from which the copy came.
/// Returns only if the row is an entry with a body, `whole` unpacks to it, and `ty` to its type.
/// The answer is the entry without its body, made by the lasting machine `m`.
/// The entry of a definition whose body is still to come.
/// The entry of a definition, while `g` has only a stub: an entry with no body, whose seal is a STAR of one more than this place.
/// The id of a data declaration; of any other part, one that none has.
/// The item comes to name these too, at a height that is no greater than it was.
/// The key and the entry of a copy from a place of the shelf that was not empty, made by the lasting machine `m`.
/// The key is among the first 64.
/// The key of what the node names, or else `nothing`.
/// The keys of what the part names, for `commit`.
/// The keys on which a part rests: its `names`, and the sorts that are bound.
/// The part stands. `heights` is advice: that of a new item, or for a gift key, height, key, height… of what has to sink below it.
/// The row that the part would add; of a judgment, its terms. `told`: the door's levels.
fn above_all(order: &Vec<Vec<T>>, it: T) {
fn add(m: &mut M, s: &mut Session, k: u64, named: Vec<T>, row: T, height: u64) {
fn add_binding(m: &mut M, s: &mut Session, p: &Part, ext: u64, k: u64, answer: u64) {
fn definition(m: &mut M, made: &Vec<T>, arity: u64, kind: u8, ty: T, body: u64) -> T {
fn entry(m: &mut M, arity: u64, ty: T, body: T, seal: T) -> T {
fn give(m: &mut M, s: &mut Session, p: &Part, row: T, named: Vec<T>, heights: &Vec<u64>) {
fn has_key(keys: &Vec<T>, k: u64) -> bool {
fn judge_entry(m: &mut M, g: &G, it: T) {
fn judgment(m: &mut M, g: &G, kind: u8, a: T, b: T, ty: T) -> bool {
fn late(g: &G, id: u64) -> T {
fn lower(m: &mut M, order: &mut Vec<Vec<T>>, k: u64, height: u64, mut names: Vec<T>) {
fn lower_all(m: &mut M, order: &mut Vec<Vec<T>>, heights: &Vec<u64>) {
fn mentions(m: &mut M, mut out: Vec<T>, nodes: &Vec<Node>, own: u64) -> Vec<T> {
fn named(n: &Node, nothing: u64) -> u64 {
fn own_id(p: &Part) -> u64 {
fn rests_on(m: &mut M, s: &Session, mut out: Vec<T>) -> Vec<T> {
fn sort_if_bound(m: &mut M, s: &Session, mut out: Vec<T>, x: u64) -> Vec<T> {
pub fn begin(m: &mut M) -> Session {
pub fn commit(
pub fn judge(m: &mut M, g: &mut G, p: &Part, row: T) -> u64 {
pub fn names(m: &mut M, p: &Part) -> Vec<T> {
pub fn packs(h: &mut store::Heap, m: &mut M, row: T, ty: &Packed, whole: &Packed) -> T {
pub fn prepare(m: &mut M, g: &G, told: &Vec<Vec<u64>>, p: &Part, plan: &Vec<usize>) -> T {
pub fn shelve(
pub fn unpacked(m: &mut M, it: &Shelved) -> (u64, T) {
pub fn unshelve(s: &mut Session, place: usize, k: u64, row: T) {
pub struct Session {
pub struct Shelved {
use crate::globals::{key, store_row, stored};
use crate::packed::{Packed, unpack};
use crate::prelude::*;
use crate::wire::{Body, Node, Part};
use crate::{bind, check, cof, declare, derive, kan, load};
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
}
}
