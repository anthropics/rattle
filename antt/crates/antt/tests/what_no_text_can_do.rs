


            .add_data(&sig)
            .add_record(&sig)
            .map(drop)
            .map(drop)
            cons: vec![],
            Err(e) => assert_eq!(e.kind, ErrorKind::LevelScope, "{what} over u alone: {e}"),
            fields: vec![],
            indices: vec![],
            level: u_or_v(),
            level: u_or_v(),
            level_names: names(over),
            level_names: names(over),
            name: "D".into(),
            name: "R".into(),
            Ok(()) => panic!("{what} over u alone was admitted"),
            panic!("{what} over u and v was refused: {e}");
            params: vec![],
            params: vec![],
            sorts: vec![sort],
        g.add_definition("t", over, above, universe).map(drop)
        if let Err(e) = over_both {
        judged(Globals::on(antt_terms::StackBudget::UNLIMITED))
        judged(Globals::on(antt_terms::StackBudget::UNLIMITED))
        let above = ts.add(Tm::Type(ts.level(u_or_v().plus(1).expect("a small level"))));
        let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
        let sig = DataSig {
        let sig = RecordSig {
        let sort = SortSig {
        let ts = g.terms();
        let universe = ts.add(Tm::Type(ts.level(u_or_v())));
        match over_u {
        }
        }
        };
        };
        };
    hold("a data declaration", data(&["u"]), data(&["u", "v"]));
    hold("a definition", definition(&["u"]), definition(&["u", "v"]));
    hold("a record", record(&["u"]), record(&["u", "v"]));
    let data = |over: &[&str]| {
    let definition = |over: &[&str]| {
    let hold = |what: &str, over_u: Result<(), Error>, over_both: Result<(), Error>| {
    let names = |over: &[&str]| over.iter().map(|&name| name.to_string()).collect();
    let record = |over: &[&str]| {
    let u_or_v = || Level::param(LevelParam(0), 0).max(&Level::param(LevelParam(1), 0));
    };
    };
    };
    };
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A caller of the Rust API (`docs/kernel/interface.md`) can do what no text can: hand a door (an entry point that
//! admits a declaration) a level that no text spells. The door has to refuse.
/// (`docs/kernel/interface.md`, "The scope pass"). A text cannot say it, since its reader knows no
/// `u ⊔ v` in a declaration over `u` alone: in `t : Type ((u ⊔ v) + 1) = Type (u ⊔ v)`, and as the
/// level name that is not declared. Over both `u` and `v` each is admitted.
/// universe that a record and a data declaration state for themselves. Every level is to be in scope
fn a_level_over_a_parameter_that_the_declaration_lacks_is_refused() {
use antt_elab::session::kernel::judged;
use antt_terms::data::{DataSig, SortSig};
use antt_terms::level::{Level, LevelParam};
use antt_terms::record::RecordSig;
use antt_terms::syntax::Tm;
use antt_terms::{Error, ErrorKind, Globals};
}
