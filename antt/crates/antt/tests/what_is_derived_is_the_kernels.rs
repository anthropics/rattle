// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a session derives from a declaration, for prints, hashes and the export, is what the kernel takes it to be.

use antt_terms::globals::Statement;
use antt_terms::level::{Level, LevelParam};
use antt_terms::syntax::{ConRef, SortRef, Tm};

#[test]
fn the_kernel_types_formers_eliminators_and_constructors_so() {
    let root = concat!(env!("CARGO_MANIFEST_DIR"), "/../../fixtures/accept");
    let folders = std::fs::read_dir(root).unwrap();
    let files = folders.flat_map(|it| std::fs::read_dir(it.unwrap().path()).unwrap());
    let files = files.map(|it| it.unwrap().path());
    let files = Vec::from_iter(files.filter(|it| it.extension().is_some_and(|it| it == "antt")));
    let asked = antt_terms::with_large_stack(move |stack| {
        let mut asked = 0;
        for file in files {
            let mut session = antt_elab::session::kernel::core_session(stack);
            let text = std::fs::read_to_string(&file).unwrap();
            session.load(&text).unwrap();
            let (g, ts) = (session.globals(), session.globals().terms());
            let own = |n| {
                let each = |k| ts.level(Level::param(LevelParam(k), 0));
                ts.level_args(&Vec::from_iter((0..n).map(each)))
            };
