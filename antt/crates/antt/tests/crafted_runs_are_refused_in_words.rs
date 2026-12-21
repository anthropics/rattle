// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The reader of the binary item form answers a malformed body with an error in words, never with a
//! panic (`crates/antt-text/src/binary.rs`). A system's run holds a cofibration and a term for each
//! clause, and a box's holds four parts and three for each tube. Each test takes an encoding that
//! loads and gives one run a length that its form does not take.

use antt_elab::session::kernel::core_session;
use antt_terms::globals::ItemRef;
use antt_text::binary::tag;
use antt_text::{Item, Pool, Schedule};

fn encoded(src: &str) -> Vec<u8> {
    let mut s = core_session(antt_terms::StackBudget::UNLIMITED);
    s.load(src).expect("admitted");
    let items: Vec<ItemRef> = (s.items().iter())
        .map(|it| match *it {
            Item::Def(d) => ItemRef::Def(d),
            Item::Data(x) => ItemRef::Data(x),
            Item::Record(r) => ItemRef::Record(r),
        })
        .collect();
    antt_text::binary::encode(s.globals(), &items, &|x| s.data_sig(x).cloned()).expect("encodable")
}

/// What a fresh session says of `bytes`: `Ok` if it loads them, else the refusal's words. A panic
/// fails the test.
fn loaded(bytes: &[u8]) -> Result<(), String> {
    let mut s = core_session(antt_terms::StackBudget::UNLIMITED);
    s.load_items(bytes, "", &Pool::new(0), Schedule::Fifo)
        .map(|_| ())
        .map_err(|e| e.to_string())
}

/// Every place in `bytes` where `form`'s tag is followed by the length `len`, altered by `alter`.
fn each_altered(
    bytes: &[u8],
    form: u8,
    len: u8,
    alter: impl Fn(&mut Vec<u8>, usize),
) -> Vec<Vec<u8>> {
