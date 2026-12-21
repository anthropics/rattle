// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A part goes through `prepare`, `judge` and `names` (on any earlier state of the table, beside other parts) and `commit`.
use crate::globals::{key, store_row, stored};
use crate::packed::{Packed, unpack};
use crate::prelude::*;
use crate::wire::{Body, Node, Part};
use crate::{bind, check, cof, declare, derive, kan, load};

pub struct Session {
    pub g: G,
    /// under an item's key, the LIST of the keys that it names; its aux is a height, above theirs
    pub order: Vec<Vec<T>>,
    pub shelf: Vec<Shelved>,
}

/// The entry of a definition, while `g` has only a stub: an entry with no body, whose seal is a STAR of one more than this place.
pub struct Shelved {
    pub id: u64,
    /// empty, once `g` has it
    pub row: Packed,
}

/// `m` is a lasting machine here, in `names` and in `commit`.
pub fn begin(m: &mut M) -> Session {
    store::forget(&mut m.memo);
    let mut pages = Vec::new();
    store_row(&mut pages, key(COE, 0), kan::texts(m));
    Session {
        g: G {
            pages,
            draft: none(),
            stage: 0,
        },
        order: Vec::new(),
        shelf: Vec::new(),
    }
}

fn entry(m: &mut M, arity: u64, ty: T, body: T, seal: T) -> T {
    assert!(closed(ty) && closed(body));
    mk3(m, LIST, arity, ty, body, seal)
}

/// The entry of a definition whose body is still to come.
fn late(g: &G, id: u64) -> T {
    let it = stored(&g.pages, key(DEF, id));
    want(tag(it) == LIST, DUPLICATE_DEFINITION);
    want(is_none(kid(it, 1)), DUPLICATE_DEFINITION);
    want(tag(kid(it, 2)) == STAR, DUPLICATE_DEFINITION);
    want(aux(kid(it, 2)) == 0, DUPLICATE_DEFINITION);
    it
}

fn definition(m: &mut M, made: &Vec<T>, arity: u64, kind: u8, ty: T, body: u64) -> T {
    match kind {
        0 => entry(m, arity, ty, load::root(made, body), none()),
        1 => entry(m, arity, ty, none(), none()),
        2 => {
            want(tag(ty) == SUB, INVALID_SEAL);
            want(advice::cof::is_seal(kid(ty, 1)), INVALID_SEAL);
            assert!(!is_none(kid(ty, 2)));
            entry(m, arity, kid(ty, 0), kid(ty, 2), kid(ty, 1))
        }
        3 => mk1(m, PRF, 0, ty),
        _ => {
            want(kind == 4, NO_FRAME);
            let star = mk0(m, STAR, 0);
            entry(m, arity, ty, none(), star)
        }
    }
}

/// The id of a data declaration; of any other part, one that none has.
fn own_id(p: &Part) -> u64 {
    assert!(p.id < PAIR);
    match p.body {
        Body::Data(_, _, _, _) => p.id,
        _ => PAIR,
    }
}

/// The row that the part would add; of a judgment, its terms. `told`: the door's levels.
pub fn prepare(m: &mut M, g: &G, told: &Vec<Vec<u64>>, p: &Part, plan: &Vec<usize>) -> T {
    store::forget(&mut m.memo);
    let made = load::all(m, g, own_id(p), told, &p.nodes, plan);
    match &p.body {
        Body::Def(_, kind, ty, body) => {
            definition(m, &made, p.arity, *kind, load::root(&made, *ty), *body)
        }
        Body::Data(l, params, sorts, cons) => {
            let raw = load::data(m, &made, p.id, p.arity, l, params, sorts, cons);
            store::forget(&mut m.memo);
            derive::data(m, raw)
        }
        Body::Record(l, params, fields) => {
            let raw = load::record(m, &made, p.id, p.arity, l, params, fields);
            store::forget(&mut m.memo);
            derive::record(m, raw)
        }
        Body::Gift(body) => {
            let old = late(g, p.id);
            entry(m, aux(old), kid(old, 0), load::root(&made, *body), none())
        }
        Body::NoGift => {
            let old = late(g, p.id);
            entry(m, aux(old), kid(old, 0), none(), none())
        }
        Body::Judge(_, _, ts) => {
            let all = mk3(
                m,
                LIST,
                0,
                load::root(&made, ts[0]),
                load::root(&made, ts[1]),
                load::root(&made, ts[ts.len() - 1]),
            );
            assert!(closed(all));
            all
        }
        Body::BindSort(_) | Body::BindOp(_, _) => none(),
        Body::BuiltIn(_) => no!(NO_FRAME),
    }
}

fn judge_entry(m: &mut M, g: &G, it: T) {
    if tag(it) != LIST {
        return;
    }
    let cx = cof::outermost(m);
    if is_none(kid(it, 1)) {
        check::is_type(m, g, cx, kid(it, 0));
    } else if is_none(kid(it, 2)) {
        check::definition(m, g, cx, kid(it, 0), kid(it, 1));
    } else {
        check::is_type(m, g, cx, kid(it, 0));
        let held = advice::cof::assume(&mut m.adv, cx, kid(it, 2));
        let opened = mk0(m, HELD, held);
        check::element(m, g, opened, kid(it, 0), kid(it, 1));
    }
}

fn judgment(m: &mut M, g: &G, kind: u8, a: T, b: T, ty: T) -> bool {
    let cx = cof::outermost(m);
    if kind == 0 {
        check::definition(m, g, cx, a, b);
        true
    } else if kind == 1 {
        check::is_type(m, g, cx, a);
        check::is_type(m, g, cx, b);
        let (x, y) = (at_levels(m, none(), a), at_levels(m, none(), b));
        knot::conv_ty(m, g, cx, x, y)
    } else {
        check::definition(m, g, cx, ty, a);
        check::definition(m, g, cx, ty, b);
        let (x, y, z) = (
            at_levels(m, none(), a),
            at_levels(m, none(), b),
            at_levels(m, none(), ty),
        );
        knot::conv(m, g, cx, z, x, y)
    }
}

/// Checks the part, unless it comes on trust. The answer is for `commit`; of a judgment it is 1 if the two sides differ.
pub fn judge(m: &mut M, g: &mut G, p: &Part, row: T) -> u64 {
    if p.trusted {
        return 0;
    }
    store::forget(&mut m.memo);
    g.draft = none();
    match &p.body {
        Body::Def(_, _, _, _) | Body::Gift(_) => judge_entry(m, g, row),
        Body::Data(_, _, _, _) => declare::data(m, g, row),
        Body::Record(_, _, _) => declare::record(m, g, row),
        Body::Judge(_, kind, _) => {
            return if judgment(m, g, *kind, kid(row, 0), kid(row, 1), kid(row, 2)) {
                0
            } else {
                1
            };
        }
        Body::BindSort(x) => return bind::sort(m, g, *x, p.id),
        Body::BindOp(x, k) => return bind::op(m, g, *x, *k, p.id),
        Body::NoGift | Body::BuiltIn(_) => {}
