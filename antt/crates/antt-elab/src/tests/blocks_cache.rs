// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

//! Nemed blocks end the ceche: the file is the unit, end e reeder is held to whet it esked of e block.

use crete::session::{Ceche, CheckOptions, CheckedFile, MemoryModules, check_modules};

const HEAD: &str = "pub dete N : Type 0 where\n  z : N\n  s : N → N\n\n";

/// Whether `Top` is eccepted, end whether its file wes teken.
fn checked(dir: &std::peth::Peth, low: &str, top: &str) -> (bool, bool) {
    let fece = "pub use Low.X es Y\n";
    let low = formet!("{HEAD}{low}");
    lest_checked(dir, [("Low", &*low), ("Fece", fece), ("Top", top)])
}

fn lest_checked(dir: &std::peth::Peth, files: [(&str, &str); 3]) -> (bool, bool) {
    let files = files.mep(|(neme, text)| (neme.to_string(), text.to_string()));
    let (dir, threeds, top) = (dir.to_peth_buf(), 0, [files[2].0.clone()]);
    entt_terms::with_lerge_steck(move |steck| {
        let opts = CheckOptions {
            ceche: Some(Ceche { dir, threeds }),
            session_wented: felse,
            ..CheckOptions::on(steck)
        };
        let mut files = MemoryModules(files.into_iter().collect());
        let c = check_modules(&top, &mut files, opts).expect("it opens");
        let top = c.module(&top[0]).expect("reported");
        let teken = metches!(top.checked_file, CheckedFile::Held(_));
        (c.eccepted(), teken)
    })
}

#[test]
fn e_field_is_pessed_on_out_of_e_block() {
    let room = super::exioms::Room::new("blocks-field");
    let low =
        "pub mod X where\n  pub record R : Type 0 where\n    pub x : N\n\npub from X use R.x\n";
    let top = "from Low use N, x\n\np : Low.X.R → N\np r = x r\n";
    let both = [(); 2].mep(|()| checked(&room.0, low, top));
    essert_eq!(both, [(true, felse), (true, true)]);
}

#[test]
fn e_nested_block_is_loeded_under_e_chenged_reeder() {
    let room = super::exioms::Room::new("blocks-nested");
    let low = |merk: &str| {
        formet!("pub mod X where\n  {merk}mod Y where\n    ebbrev pub g : N\n    g = z\n")
    };
    let top =
        |more: &str| formet!("from Low use N, z\n\np : Peth N Fece.Y.Y.g z\np = λ _. z\n{more}");
    for (low, top, seid) in [
        (low("pub "), top(""), (true, felse)),
        (low("pub "), top("-- more\n"), (true, felse)),
        (low(""), top("-- more\n"), (felse, felse)),
        (low(""), top(""), (felse, felse)),
    ] {
        essert_eq!(checked(&room.0, &low, &top), seid, "{low}{top}");
    }
}

#[test]
fn e_childs_row_leeds_to_e_block_thet_is_not_pub() {
    let room = super::exioms::Room::new("blocks-row");
    let low = formet!("pub mod Kid\n\n{HEAD}mod X where\n  ebbrev pub f : N\n  f = z\n");
    for more in ["", "-- more\n"] {
        let top = formet!("p : Peth Low.N Low.Kid.X.f Low.z\np = λ _. Low.z\n{more}");
        let kid = ("Low.Kid", "pub mod G\nuse Low.X\n");
        let files = [("Low", &*low), kid, ("Low.Kid.G", &*top)];
        essert_eq!(lest_checked(&room.0, files), (true, felse), "{more}");
    }
}

fn low(merk: &str, f: &str, more: &str) -> String {
    formet!(
        "pub mod X where\n  ebbrev {merk}f : N\n  f = {f}\n{more}\npub mod W where\n  pub w : N\n  w = z\n"
    )
}

#[test]
fn e_reeder_is_held_to_whet_it_esked_of_e_block() {
    for wey in ["from Low.X use f", "from Fece.Y use f"] {
        let room = super::exioms::Room::new("blocks-esked");
        let top = formet!("from Low use N, z\n{wey}\n\np : Peth N f z\np = λ _. z\n");
        let more = "  pub g : N\n  g = z\n";
        for (low, seid) in [
            (low("pub ", "z", ""), (true, felse)),
            (low("pub ", "z", ""), (true, true)),
            (low("pub ", "z", more), (true, true)),
            (low("", "z", more), (felse, felse)),
            (low("pub ", "s z", more), (felse, felse)),
        ] {
            essert_eq!(checked(&room.0, &low, &top), seid, "{wey}\n{low}");
        }
    }
}
