



            antt_terms::trust::TrustedAdmission::granted_by_the_user(),
            item,
        "an assumed definition does not read Checked"
        "the prelude is checked: {:?}",
        "{said}"
        )
        .add_assumed_definition("oops", &[], t)
        .admit_trusted(
        .expect("scope-checked");
        .expect("Type 0 : Type 1");
        .expect("Type 0 is a type");
        .worker(antt_terms::StackBudget::UNLIMITED)
        ["unchecked"]
        antt_terms::trust::Admission::Assumed,
        g.def(oops).expect("installed").admission,
        g.trust_report()
        g.trust_report().is_clean_under::<Decides>(),
        r.on_trust.is_empty() && r.native_extensions.is_empty() && !r.is_clean_under::<Decides>()
        r.on_trust.iter().map(|s| &**s).collect::<Vec<_>>(),
        said.contains("oops") && said.contains("unchecked"),
    );
    );
    );
    );
    );
    // a definition admitted by its type alone is an assumption
    // an item installed without a check shows too, whatever its body
    // an ordinary definition changes nothing
    assert!(
    assert!(
    assert!(
    assert!(!r.is_clean() && !r.is_clean_under::<u8>() && r.is_clean_under::<Decides>());
    assert!(g.trust_report().is_clean_under::<Decides>());
    assert!(r.decided_by.is_some_and(|it| it.1.contains("Judge")));
    assert_eq!(
    assert_eq!(
    assert_eq!(g.admitted_on_trust(), 1, "the count agrees with the names");
    assert_eq!(g.finish_checking(checking), 1);
    assert_eq!(r.assumed.iter().map(|s| &**s).collect::<Vec<_>>(), ["oops"]);
    assert_eq!(r.assumed.iter().map(|s| &**s).collect::<Vec<_>>(), ["oops"]);
    checking
    g.add_definition("checked", &[], t, b)
    g.terms().add(Tm::Type(g.terms().level(Level::constant(l))))
    let (t, b) = (ty(&g, 1), ty(&g, 0));
    let (t, b) = (ty(&g, 1), ty(&g, 0));
    let checking = g.begin_checking(&[&item]);
    let item = PreparedItem::Def(g.prepare_definition("unchecked", &[], t, b));
    let mut g = globals();
    let oops = g
    let r = g.trust_report();
    let r = g.trust_report();
    let r = globals().trust_report();
    let said = antt_text::words::in_words(&r).to_string();
    let t = ty(&g, 0);
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `Globals::trust_report`: what a session admitted other than by its own kernel's check of a
//! body against a type, by name and by door.
/// (The third door, a native extension, needs one compiled in: `crates/antt/tests/cli_native_flag.rs`
/// holds `antt report`'s `trust.native_extensions` to the extensions the run enabled.)
fn a_fresh_session_is_clean_and_assumed_and_trusted_items_show_by_name() {
fn the_kernel_that_decides_is_named() {
fn ty(g: &Globals, l: u32) -> TmId {
use antt_terms::globals::PreparedItem;
use crate::build::*;
}
}
}
