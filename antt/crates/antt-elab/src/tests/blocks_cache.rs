// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Named blocks and the cache: the file is the unit, and a reader is held to what it asked of a block.

use crate::session::{Cache, CheckOptions, CheckedFile, MemoryModules, check_modules};

const HEAD: &str = "pub data N : Type 0 where\n  z : N\n  s : N → N\n\n";

/// Whether `Top` is accepted, and whether its file was taken.
fn checked(dir: &std::path::Path, low: &str, top: &str) -> (bool, bool) {
    let face = "pub use Low.X as Y\n";
    let low = format!("{HEAD}{low}");
    last_checked(dir, [("Low", &*low), ("Face", face), ("Top", top)])
}

fn last_checked(dir: &std::path::Path, files: [(&str, &str); 3]) -> (bool, bool) {
    let files = files.map(|(name, text)| (name.to_string(), text.to_string()));
    let (dir, threads, top) = (dir.to_path_buf(), 0, [files[2].0.clone()]);
    antt_terms::with_large_stack(move |stack| {
        let opts = CheckOptions {
            cache: Some(Cache { dir, threads }),
            session_wanted: false,
            ..CheckOptions::on(stack)
        };
        let mut files = MemoryModules(files.into_iter().collect());
        let c = check_modules(&top, &mut files, opts).expect("it opens");
        let top = c.module(&top[0]).expect("reported");
        let taken = matches!(top.checked_file, CheckedFile::Held(_));
        (c.accepted(), taken)
    })
}

#[test]
fn a_field_is_passed_on_out_of_a_block() {
    let room = super::axioms::Room::new("blocks-field");
    let low =
        "pub mod X where\n  pub record R : Type 0 where\n    pub x : N\n\npub from X use R.x\n";
    let top = "from Low use N, x\n\np : Low.X.R → N\np r = x r\n";
    let both = [(); 2].map(|()| checked(&room.0, low, top));
    assert_eq!(both, [(true, false), (true, true)]);
}

#[test]
fn a_nested_block_is_loaded_under_a_changed_reader() {
    let room = super::axioms::Room::new("blocks-nested");
    let low = |mark: &str| {
        format!("pub mod X where\n  {mark}mod Y where\n    abbrev pub g : N\n    g = z\n")
