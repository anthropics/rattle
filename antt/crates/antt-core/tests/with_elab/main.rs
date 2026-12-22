





            .map(|it| (&**item_name(g, it).expect("held"), hash(it))),
        check(&dir, Some(&into), stack);
        dir: dir.into(),
        g.item_refs()
        into
        ItemRef::Data(x) => format!("{:?}", g.data_hash(x)),
        ItemRef::Def(d) => format!("{:?}", (g.iface_hash(d), g.body_hash(d))),
        ItemRef::Record(r) => format!("{:?}", g.record_hash(r)),
        threads: 0,
    )
    antt_terms::with_large_stack(move |stack| {
    BTreeMap::from_iter(
    checked.unwrap_or_else(|_| panic!("no session")).session
    let checked = check_project(&project, &project.check_order(), opts);
    let hash = |it| match it {
    let mut opts = CheckOptions::on(stack);
    let natives = NativeRegistry::new(antt_native::ALL).select("nat,char,string");
    let project = antt_elab::project::Project::read(&dir.join("antt-project.json"));
    let project = project.expect("a project");
    opts.allow_holes = true;
    opts.cache = cache.map(|dir| Cache {
    opts.natives = natives.expect("they are there");
    })
    });
    };
#[expect(dead_code)]
#[path = "../../src/built_in.rs"]
#[path = "../common/mod.rs"]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! antt-core held to the elaborator: what it has built in, and files that the elaborator wrote. The tests that need no elaborator are in tests/core.
/// Each item's name, with hashes of its terms as trees.
/// The cache folder `into`, after a check of the project at `dir`.
/// The elaborator's check of the project at `dir`, with holes allowed and the extensions enabled.
fn check(dir: &Path, cache: Option<&str>, stack: StackBudget) -> LibraryChecked {
fn filled(dir: PathBuf, into: String) -> String {
fn hashes(g: &Globals) -> BTreeMap<&str, String> {
mod built_in;
mod common;
mod made;
mod written;
use antt_elab::session::{Cache, CheckOptions, LibraryChecked, check_project};
use antt_terms::globals::ItemRef;
use antt_terms::native::NativeRegistry;
use antt_terms::{Globals, StackBudget};
use antt_text::digest::Hashed;
use antt_text::session::item_name;
use common::*;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
}
}
}
