









            (low("", "z", more), (false, false)),
            (low("pub ", "s z", more), (false, false)),
            (low("pub ", "z", ""), (true, false)),
            (low("pub ", "z", ""), (true, true)),
            (low("pub ", "z", more), (true, true)),
            ..CheckOptions::on(stack)
            assert_eq!(checked(&room.0, &low, &top), said, "{way}\n{low}");
            cache: Some(Cache { dir, threads }),
            session_wanted: false,
        "pub mod X where\n  abbrev {mark}f : N\n  f = {f}\n{more}\npub mod W where\n  pub w : N\n  w = z\n"
        "pub mod X where\n  pub record R : Type 0 where\n    pub x : N\n\npub from X use R.x\n";
        (c.accepted(), taken)
        (low(""), top(""), (false, false)),
        (low(""), top("-- more\n"), (false, false)),
        (low("pub "), top(""), (true, false)),
        (low("pub "), top("-- more\n"), (true, false)),
        ] {
        assert_eq!(checked(&room.0, &low, &top), said, "{low}{top}");
        assert_eq!(last_checked(&room.0, files), (true, false), "{more}");
        for (low, said) in [
        format!("pub mod X where\n  {mark}mod Y where\n    abbrev pub g : N\n    g = z\n")
        let c = check_modules(&top, &mut files, opts).expect("it opens");
        let files = [("Low", &*low), kid, ("Low.Kid.G", &*top)];
        let kid = ("Low.Kid", "pub mod G\nuse Low.X\n");
        let more = "  pub g : N\n  g = z\n";
        let mut files = MemoryModules(files.into_iter().collect());
        let opts = CheckOptions {
        let room = super::axioms::Room::new("blocks-asked");
        let taken = matches!(top.checked_file, CheckedFile::Held(_));
        let top = c.module(&top[0]).expect("reported");
        let top = format!("from Low use N, z\n{way}\n\np : Path N f z\np = λ _. z\n");
        let top = format!("p : Path Low.N Low.Kid.X.f Low.z\np = λ _. Low.z\n{more}");
        |more: &str| format!("from Low use N, z\n\np : Path N Face.Y.Y.g z\np = λ _. z\n{more}");
        }
        };
    )
    ] {
    antt_terms::with_large_stack(move |stack| {
    assert_eq!(both, [(true, false), (true, true)]);
    for (low, top, said) in [
    for more in ["", "-- more\n"] {
    for way in ["from Low.X use f", "from Face.Y use f"] {
    format!(
    last_checked(dir, [("Low", &*low), ("Face", face), ("Top", top)])
    let (dir, threads, top) = (dir.to_path_buf(), 0, [files[2].0.clone()]);
    let both = [(); 2].map(|()| checked(&room.0, low, top));
    let face = "pub use Low.X as Y\n";
    let files = files.map(|(name, text)| (name.to_string(), text.to_string()));
    let low =
    let low = format!("pub mod Kid\n\n{HEAD}mod X where\n  abbrev pub f : N\n  f = z\n");
    let low = format!("{HEAD}{low}");
    let low = |mark: &str| {
    let room = super::axioms::Room::new("blocks-field");
    let room = super::axioms::Room::new("blocks-nested");
    let room = super::axioms::Room::new("blocks-row");
    let top =
    let top = "from Low use N, x\n\np : Low.X.R → N\np r = x r\n";
    }
    }
    }
    })
    };
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Named blocks and the cache: the file is the unit, and a reader is held to what it asked of a block.
/// Whether `Top` is accepted, and whether its file was taken.
const HEAD: &str = "pub data N : Type 0 where\n  z : N\n  s : N → N\n\n";
fn a_childs_row_leads_to_a_block_that_is_not_pub() {
fn a_field_is_passed_on_out_of_a_block() {
fn a_nested_block_is_loaded_under_a_changed_reader() {
fn a_reader_is_held_to_what_it_asked_of_a_block() {
fn checked(dir: &std::path::Path, low: &str, top: &str) -> (bool, bool) {
fn last_checked(dir: &std::path::Path, files: [(&str, &str); 3]) -> (bool, bool) {
fn low(mark: &str, f: &str, more: &str) -> String {
use crate::session::{Cache, CheckOptions, CheckedFile, MemoryModules, check_modules};
}
}
}
}
}
}
}
