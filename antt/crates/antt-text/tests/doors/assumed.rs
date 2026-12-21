// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A definition admitted WITHOUT a body (`Globals::add_assumed_definition`, the door by which an axiom, or a
//! declaration with holes under `antt check --allow-holes`, is checked and goes in; docs/kernel/interface.md): it is typed by
//! its declared type, unfolds to nothing, and is convertible with itself at the same level
//! arguments and with nothing else — the variable rule. Nothing admitted AGAINST it can depend
//! on a body it does not have, which is what makes such an admission survive any later body.

use crate::build::*;
use crate::data::nat;
use antt_terms::error::ErrorKind;
use antt_terms::globals::DefBody;
use antt_terms::syntax::ConRef;

/// `k : ℕ` assumed, and ℕ's constructors.
struct Setup {
    b: B,
    nat: TmId,
    zero: ConRef,
    suc: ConRef,
    k: DefId,
}

fn setup() -> Setup {
    let mut b = B::new();
    let (sort, zero, suc) = nat(&mut b);
    let nat = b.t().add(Tm::DataTy(sort, b.t().level_args(&[])));
    let k =
        b.g.add_assumed_definition("k", &[], nat)
            .expect("ℕ is a type");
    Setup {
        b,
        nat,
        zero,
        suc,
        k,
    }
}

#[test]
fn an_assumed_definition_is_published_without_a_body_and_typed_by_its_type() {
    let mut s = setup();
    let def = s.b.g.def(s.k).expect("published");
    assert_eq!(def.body, DefBody::Assumed);
    assert!(
        def.mentions.is_empty()
            || def
                .mentions
                .iter()
                .all(|m| !matches!(m, antt_terms::globals::ItemRef::Def(d) if *d == s.k))
    );
    // a reference to it infers the declared type: `suc k : ℕ` is admitted
    let suc_k = s.b.con(s.suc, &[s.b.def(s.k, &[])]);
    s.b.g
        .add_definition("sucK", &[], s.nat, suc_k)
        .expect("suc k : ℕ");
}

#[test]
fn the_type_of_an_assumed_definition_is_checked() {
    let mut b = B::new();
    let (_, zero, _) = nat(&mut b);
    // `zero` is not a type
    let not_a_type = b.con(zero, &[]);
    assert_eq!(
        b.g.add_assumed_definition("bad", &[], not_a_type)
            .map_err(|e| e.kind),
        Err(ErrorKind::CannotInfer)
    );
    // nothing was published under the name
    assert!(b.g.lookup("bad").is_none());
    // and a duplicate name is refused like any definition's
    let ty0 = b.ty(0);
    b.g.add_assumed_definition("A", &[], ty0)
        .expect("Type 0 is a type");
    assert_eq!(
        b.g.add_assumed_definition("A", &[], ty0)
            .map_err(|e| e.kind),
        Err(ErrorKind::DuplicateDefinition)
    );
}

#[test]
