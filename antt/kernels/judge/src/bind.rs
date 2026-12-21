// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What is asked of a declaration before an extension is bound to it (native-extensions.md, appendix B).

use crate::data::any_node;
use crate::globals::{Body, Data, DataId, DefId, Extension, Field, Given, Globals};
use crate::limit::{No, Res, want};
use crate::machine::Machine;
use crate::native::{gives, operation, takes};
use crate::term::{Node, Tm};
use crate::value::{Lenv, Val};
use std::sync::atomic::Ordering::{Relaxed, Release};

#[derive(PartialEq)]
enum Shape {
    Own,
    Of(Extension),
    Proof,
}

/// The fields of the sort's constructors, in order.
fn shape(x: Extension) -> &'static [&'static [Shape]] {
    match x {
        Extension::Nat => &[&[], &[Shape::Own]],
        Extension::Char => &[&[Shape::Of(Extension::Nat), Shape::Proof]],
        Extension::String => &[&[], &[Shape::Of(Extension::Char), Shape::Own]],
    }
}

const ALL: [Extension; 3] = [Extension::Nat, Extension::Char, Extension::String];
const SHAPE: &str = "InvalidSignature";
const MISUSE: &str = "Internal";

/// One sort, and no level parameter, parameter, index or dimension.
fn stands_alone(data: &Data) -> bool {
    data.levels == 0 && data.sorts.len() == 1 && data.info().plain && data.info().closed
}

/// The extension whose literals inhabit the type that is written here.
fn extension_of(g: &Globals, ty: Tm) -> Option<Extension> {
    match g.terms.node(ty) {
        Node::Data(d, ..) => ALL.into_iter().find(|&x| g.sort_of(x) == Some(d)),
        _ => None,
    }
}

/// Every definition that the type reaches has a body to compute by, or is a bound operation.
fn computes_everywhere(g: &Globals, ty: Tm) -> bool {
    let (mut work, mut seen) = (vec![ty], Default::default());
    while let Some(t) = work.pop() {
        let stuck = any_node(&g.terms, t, &mut seen, |node| match node {
            Node::Def(d, _) if g.def(d).native.load(Relaxed) == 0 => {
                match (g.def(d).body, g.given(d)) {
                    (Body::Defined(body), _) | (Body::Late, Given::Body(body)) => {
                        work.extend([g.def(d).ty, body]);
                        false
                    }
                    _ => true,
                }
            }
            node => matches!(node, Node::Sym(_)),
        });
        if stuck {
            return false;
        }
