// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The message under each of an item's digests (`docs/export-format.md`, section 3): SHA-256 of
//! these bytes is the digest. `tests/digests.rs` holds each to `antt_text::digest`'s.

use crate::stream::{Bytes, root};
use antt_terms::Globals;
use antt_terms::data::{DataDecl, Face};
use antt_terms::globals::{Def, DefBody};
use antt_terms::record::RecordDecl;

/// Under `antt_text::digest::Hashed::iface_hash`: the level arity and the type. A sealed constant's begins with a string of
/// its own: a reference to it has another type than one to a definition that declares the same type. A
/// proposition symbol's has a string of its own too, and its bound after the type.
pub fn def_interface<M: Bytes + Default>(g: &Globals, d: &Def) -> M {
    let mut m = M::default();
    m.str(match d.body {
        DefBody::Sealed => "antt sealed iface",
        DefBody::Symbol(_) => "antt symbol iface",
        DefBody::Checked(_) | DefBody::Assumed | DefBody::Withheld => "antt def iface",
    });
    m.u32(d.level_params);
    root(g.terms(), g, d.ty, &mut m);
    if let DefBody::Symbol(bound) = d.body {
        root(g.terms(), g, bound, &mut m);
    }
    m
}

/// Under `antt_text::digest::Hashed::body_hash`: the body, with no level arity; for a definition that has none, a fixed
/// string.
pub fn def_body<M: Bytes + Default>(g: &Globals, d: &Def) -> M {
    let mut m = M::default();
    match d.body {
        DefBody::Checked(body) => {
            m.str("antt def body");
            root(g.terms(), g, body, &mut m);
        }
        DefBody::Assumed => m.str("antt def assumed"),
        DefBody::Sealed => m.str("antt def sealed"),
        DefBody::Symbol(_) => m.str("antt def symbol"),
        DefBody::Withheld => unreachable!("{:?}: it unwinds", d.body.term()),
    }
    m
}

/// Under `antt_text::digest::Hashed::record_hash`.
pub fn record<M: Bytes + Default>(g: &Globals, r: &RecordDecl) -> M {
    let (ts, mut m) = (g.terms(), M::default());
    m.str("antt record decl");
    m.str(&r.name);
