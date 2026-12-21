// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! antt-core as a program, on core texts and on checked files that are written here from core text. These tests use no elaborator; tests/with_elab holds the program to it.

#[path = "../../src/built_in.rs"]
#[expect(dead_code)]
mod built_in;
#[path = "../common/mod.rs"]
mod common;
mod forged;
mod honest;
mod literals;
mod mixed;
mod shown;

use antt_terms::globals::ItemRef;
use antt_terms::native::NativeRegistry;
use antt_terms::trust::TrustedAdmission;
use antt_terms::{Globals, StackBudget};
use antt_text::binary::{NodeLists, Source, encode_with};
use antt_text::door::client::Client;
use antt_text::{Item, Pool, Session};
use common::*;

/// What a body holds after its items. The program reads none of it, and the digest leaves out what the module shows.
const DIRECTORY: &[u8] = b"dd";
const SHOWS: &[u8] = b"sss";
const READS: &[u8] = b"rrrr";

#[derive(Clone, Copy, PartialEq)]
enum Written {
    Alone,
    OverTheBuiltIn,
    /// as in a part
    WithNoBodies,
}

fn session(how: Written, stack: StackBudget) -> Globals {
    let natives = NativeRegistry::new(antt_native::ALL).select("nat,char,string");
    let g = Globals::on(stack).with_natives(natives.expect("they are there"));
    let judge = Client::of(Box::new(antt_core::Far(antt_judge::Kernel::open())));
    let g = g.before(TrustedAdmission::granted_by_the_user(), judge);
    let mut g = Session::with_globals(g).into_globals();
    if how == Written::OverTheBuiltIn {
        built_in::load(&mut g, &Pool::new(0)).expect("it is checked");
    }
    g
}

/// A checked file for each module: its name, a core text over those before it, whose items are taken on trust, and more lines for its head.
fn written(modules: &[[&str; 3]], how: Written) -> Vec<Vec<u8>> {
    let modules = Vec::from_iter(modules.iter().map(|it| it.map(String::from)));
    antt_terms::with_large_stack(move |stack| {
        let mut g = session(how, stack);
        Vec::from_iter(modules.iter().map(|[module, text, lines]| {
            let mut s = Session::on_globals(&mut g);
            let grant = TrustedAdmission::granted_by_the_user();
            s.load_trusted(text, grant).expect("it is read");
            let items = Vec::from_iter(s.items().iter().map(|it| match *it {
                Item::Def(d) => ItemRef::Def(d),
                Item::Data(d) => ItemRef::Data(d),
                Item::Record(r) => ItemRef::Record(r),
            }));
            let left_out = items.iter().filter_map(|it| match *it {
                ItemRef::Def(d) if how == Written::WithNoBodies => Some((d, Vec::new())),
                _ => None,
            });
            let lists = NodeLists::leaving_out(std::sync::Arc::new(left_out.collect()));
            let from = Source::of(s.globals());
