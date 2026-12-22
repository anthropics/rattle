









                        false
                        work.extend([g.def(d).ty, body]);
                    (Body::Defined(body), _) | (Body::Late, Given::Body(body)) => {
                    _ => true,
                    }
                // the witness is U+0000
                let env = m.frame(Lenv::NONE, [Val::nat(0)]);
                let ty = m.eval(env, ty);
                match (g.def(d).body, g.given(d)) {
                want(computes_everywhere(g, ty), SHAPE)?;
                want(m.open_record(ty).is_ok_and(|it| it.2.is_empty()), SHAPE)?;
                }
            if let (&Field::Ext(ty), Shape::Proof) = (field, wanted) {
            let cons = &g.data(e).cons;
            node => matches!(node, Node::Sym(_)),
            Node::Def(d, _) if g.def(d).native.load(Relaxed) == 0 => {
            return Err(No(SHAPE));
            return false;
            stands_alone(g.data(e)) && cons.len() >= 3 && cons.iter().all(|c| c.fields.is_empty())
            want(found(field).as_ref() == Some(wanted), SHAPE)?;
            }
            }
        &Field::Ext(ty) => Some(extension_of(g, ty).map_or(Shape::Proof, Shape::Of)),
        (gives, _) => gives.is_some() && gives == extension_of(g, ty),
        (None, Node::Data(e, ..)) => {
        _ => None,
        Extension::Char => &[&[Shape::Of(Extension::Nat), Shape::Proof]],
        Extension::Nat => &[&[], &[Shape::Own]],
        Extension::String => &[&[], &[Shape::Of(Extension::Char), Shape::Own]],
        Field::Rec { doms, .. } => doms.is_empty().then_some(Shape::Own),
        for (field, wanted) in con.fields.iter().zip(*fields) {
        if stuck {
        let Node::Pi(dom, cod) = g.terms.node(ty) else {
        let stuck = any_node(&g.terms, t, &mut seen, |node| match node {
        Node::Data(d, ..) => ALL.into_iter().find(|&x| g.sort_of(x) == Some(d)),
        SHAPE,
        stands_alone(data) && data.cons.len() == shape(x).len(),
        ty = cod;
        want(con.fields.len() == fields.len(), SHAPE)?;
        want(extension_of(g, dom) == Some(takes), SHAPE)?;
        }
        }
        }
        });
        };
    )?;
    // (a numeral's node has no flag)
    data.levels == 0 && data.sorts.len() == 1 && data.info().plain && data.info().closed
    def.native.store(op, Relaxed);
    for &takes in takes(op) {
    for (con, fields) in data.cons.iter().zip(shape(x)) {
    g.bindings.fetch_add(1, Release);
    g.bindings.fetch_add(1, Release);
    g.bound[x as usize].get_or_init(|| d);
    g.epoch.fetch_add(1, Release);
    g.epoch.fetch_add(1, Release);
    g.operations.fetch_or(1 << op, Relaxed);
    let (def, op) = (g.def(d), operation(x, k).ok_or(No(MISUSE))?);
    let (g, data) = (m.g, m.g.data(d));
    let (mut work, mut seen) = (vec![ty], Default::default());
    let fits = match (gives(op), g.terms.node(ty)) {
    let found = |field: &Field| match field {
    let free = def.native.load(Relaxed) == 0 && g.operations.load(Relaxed) >> op & 1 == 0;
    let mut ty = def.reference_type(&g.terms);
    let taken = g.sort_of(x).is_some() || ALL.iter().any(|&y| g.sort_of(y) == Some(d));
    match g.terms.node(ty) {
    match x {
    Of(Extension),
    Ok(())
    Ok(())
    Own,
    Proof,
    true
    want(
    want(!g.assumed(d) && !g.waits(d) && def.levels == 0, SHAPE)?;
    want(!taken, MISUSE)?;
    want(fits, SHAPE)?;
    want(free && g.sort_of(x).is_some(), MISUSE)?;
    want(x != Extension::Nat || g.sym(d.0) == 0, SHAPE)?;
    while let Some(t) = work.pop() {
    }
    }
    }
    }
    }
    };
    };
#[derive(PartialEq)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What is asked of a declaration before an extension is bound to it (native-extensions.md, appendix B).
/// Every definition that the type reaches has a body to compute by, or is a bound operation.
/// One sort, and no level parameter, parameter, index or dimension.
/// The declaration has the extension's shape, and its witness opens all the way down.
/// The definition has a term, and its type is written `S₁ → … → Sₖ → R` with the operation's own sorts.
/// The extension whose literals inhabit the type that is written here.
/// The fields of the sort's constructors, in order.
const ALL: [Extension; 3] = [Extension::Nat, Extension::Char, Extension::String];
const MISUSE: &str = "Internal";
const SHAPE: &str = "InvalidSignature";
enum Shape {
fn computes_everywhere(g: &Globals, ty: Tm) -> bool {
fn extension_of(g: &Globals, ty: Tm) -> Option<Extension> {
fn shape(x: Extension) -> &'static [&'static [Shape]] {
fn stands_alone(data: &Data) -> bool {
pub fn bind_op(g: &Globals, x: Extension, k: u64, d: DefId) -> Res {
pub fn bind_sort(m: &mut Machine, x: Extension, d: DataId) -> Res {
use crate::data::any_node;
use crate::globals::{Body, Data, DataId, DefId, Extension, Field, Given, Globals};
use crate::limit::{No, Res, want};
use crate::machine::Machine;
use crate::native::{gives, operation, takes};
use crate::term::{Node, Tm};
use crate::value::{Lenv, Val};
use std::sync::atomic::Ordering::{Relaxed, Release};
}
}
}
}
}
}
}
