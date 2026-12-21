





                    Face::Diag { lo, hi } => [1, lo, hi],
                    Face::End { dim, end } => [0, dim, u32::from(end)],
                    m.u32(x);
                for x in match face {
                root(ts, g, t, &mut m);
                }
                } {
            for &(face, t) in &p.boundary {
            let (f, a) = ts.field(run, k);
            m.count(p.boundary.len());
            m.str("antt def body");
            m.str(&ts.name_str(f));
            root(g.terms(), g, body, &mut m);
            root(ts, g, a, &mut m);
            }
        DefBody::Assumed => m.str("antt def assumed"),
        DefBody::Checked(_) | DefBody::Assumed | DefBody::Withheld => "antt def iface",
        DefBody::Checked(body) => {
        DefBody::Sealed => "antt sealed iface",
        DefBody::Sealed => m.str("antt def sealed"),
        DefBody::Symbol(_) => "antt symbol iface",
        DefBody::Symbol(_) => m.str("antt def symbol"),
        DefBody::Withheld => unreachable!("{:?}: it unwinds", d.body.term()),
        for k in 0..run.len() {
        if let Some(p) = &c.path {
        m.count(run.len());
        m.str(&c.name);
        m.str(&s.name);
        m.u32(c.dims);
        m.u32(c.sort);
        m.u32(s.nindices);
        root(g.terms(), g, bound, &mut m);
        root(ts, g, c.ctor_tm, &mut m);
        root(ts, g, c.ctor_ty, &mut m);
        root(ts, g, c.iota.lhs, &mut m);
        root(ts, g, c.iota.rhs, &mut m);
        root(ts, g, s.elim_ty, &mut m);
        root(ts, g, s.formation_ty, &mut m);
        }
        }
        }
    for c in &d.cons {
    for run in [r.params, r.fields] {
    for s in &d.sorts {
    if let DefBody::Symbol(bound) = d.body {
    let (ts, mut m) = (g.terms(), M::default());
    let (ts, mut m) = (g.terms(), M::default());
    let mut m = M::default();
    let mut m = M::default();
    m
    m
    m
    m
    m.count(d.cons.len());
    m.count(d.sorts.len());
    m.level(&d.level);
    m.level(&r.level);
    m.str("antt data decl");
    m.str("antt record decl");
    m.str(&r.name);
    m.str(match d.body {
    m.u32(d.level_params);
    m.u32(d.level_params);
    m.u32(r.level_params);
    match d.body {
    root(g.terms(), g, d.ty, &mut m);
    root(ts, g, r.formation_ty, &mut m);
    }
    }
    }
    }
    }
    });
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The message under each of an item's digests (`docs/export-format.md`, section 3): SHA-256 of
//! these bytes is the digest. `tests/digests.rs` holds each to `antt_text::digest`'s.
/// its own: a reference to it has another type than one to a definition that declares the same type. A
/// proposition symbol's has a string of its own too, and its bound after the type.
/// string.
/// Under `antt_text::digest::Hashed::body_hash`: the body, with no level arity; for a definition that has none, a fixed
/// Under `antt_text::digest::Hashed::data_hash`: what the kernel DERIVED from the signature, not the signature.
/// Under `antt_text::digest::Hashed::iface_hash`: the level arity and the type. A sealed constant's begins with a string of
/// Under `antt_text::digest::Hashed::record_hash`.
pub fn data<M: Bytes + Default>(g: &Globals, d: &DataDecl) -> M {
pub fn def_body<M: Bytes + Default>(g: &Globals, d: &Def) -> M {
pub fn def_interface<M: Bytes + Default>(g: &Globals, d: &Def) -> M {
pub fn record<M: Bytes + Default>(g: &Globals, r: &RecordDecl) -> M {
use antt_terms::data::{DataDecl, Face};
use antt_terms::globals::{Def, DefBody};
use antt_terms::Globals;
use antt_terms::record::RecordDecl;
use crate::stream::{Bytes, root};
}
}
}
}
