// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `Globals::trust_report`: what a session admitted other than by its own kernel's check of a
//! body against a type, by name and by door.
use crate::build::*;
use antt_terms::globals::PreparedItem;

fn ty(g: &Globals, l: u32) -> TmId {
    g.terms().add(Tm::Type(g.terms().level(Level::constant(l))))
}

/// (The third door, a native extension, needs one compiled in: `crates/antt/tests/cli_native_flag.rs`
/// holds `antt report`'s `trust.native_extensions` to the extensions the run enabled.)
#[test]
fn a_fresh_session_is_clean_and_assumed_and_trusted_items_show_by_name() {
    let mut g = globals();
    assert!(
        g.trust_report().is_clean_under::<Decides>(),
        "the prelude is checked: {:?}",
        g.trust_report()
    );
    // an ordinary definition changes nothing
    let (t, b) = (ty(&g, 1), ty(&g, 0));
    g.add_definition("checked", &[], t, b)
        .expect("Type 0 : Type 1");
    assert!(g.trust_report().is_clean_under::<Decides>());
    // a definition admitted by its type alone is an assumption
    let t = ty(&g, 0);
    let oops = g
        .add_assumed_definition("oops", &[], t)
        .expect("Type 0 is a type");
    assert_eq!(
        g.def(oops).expect("installed").admission,
        antt_terms::trust::Admission::Assumed,
        "an assumed definition does not read Checked"
    );
