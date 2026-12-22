






            alter(&mut crafted, at);
            crafted
            Item::Data(x) => ItemRef::Data(x),
            Item::Def(d) => ItemRef::Def(d),
            Item::Record(r) => ItemRef::Record(r),
            let mut crafted = bytes.to_vec();
         ok : (j : 𝕀) → hcom 0 j (Type 0) [] Two\nok = λ (j : 𝕀). box 0 j Two [] a\n",
         t = λ A x (i : 𝕀). λ [ i = 0 ]. [ i = 0 ↦ x ]\n",
        "data Two : Type 0 where\n  a : Two\n  b : Two\n\n\
        "t : (A : Type 0) (x : A) (i : 𝕀) → [ i = 0 ] → A\n\
        .collect()
        .collect();
        .filter(|&at| bytes[at] & !tag::OWN == form && bytes[at + 1] == len)
        .map(|_| ())
        .map(|at| {
        .map(|it| match *it {
        .map_err(|e| e.to_string())
        c.insert(at + 6, last);
        c.remove(at + 3);
        c[at + 1] = 1;
        c[at + 1] = 5;
        let last = c[at + 5];
        })
        })
    (4..bytes.len() - 6)
    );
    );
    alter: impl Fn(&mut Vec<u8>, usize),
    antt_text::binary::encode(s.globals(), &items, &|x| s.data_sig(x).cloned()).expect("encodable")
    assert!(words.contains("a box run of length 5"), "{words}");
    assert!(words.contains("a system run of length 1"), "{words}");
    assert_eq!(crafted.len(), 1, "the one box");
    assert_eq!(crafted.len(), 1, "the one system");
    bytes: &[u8],
    form: u8,
    len: u8,
    let bytes = encoded(
    let bytes = encoded(
    let crafted = each_altered(&bytes, tag::BOX, 4, |c, at| {
    let crafted = each_altered(&bytes, tag::SYS, 2, |c, at| {
    let items: Vec<ItemRef> = (s.items().iter())
    let mut s = core_session(antt_terms::StackBudget::UNLIMITED);
    let mut s = core_session(antt_terms::StackBudget::UNLIMITED);
    let words = loaded(&crafted[0]).expect_err("a box's run of five parts");
    let words = loaded(&crafted[0]).expect_err("a system's run of one part");
    loaded(&bytes).expect("as encoded");
    loaded(&bytes).expect("as encoded");
    s.load(src).expect("admitted");
    s.load_items(bytes, "", &Pool::new(0), Schedule::Fifo)
    });
    });
#[test]
#[test]
) -> Vec<Vec<u8>> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! clause, and a box's holds four parts and three for each tube. Each test takes an encoding that
//! loads and gives one run a length that its form does not take.
//! panic (`crates/antt-text/src/binary.rs`). A system's run holds a cofibration and a term for each
//! The reader of the binary item form answers a malformed body with an error in words, never with a
/// Every place in `bytes` where `form`'s tag is followed by the length `len`, altered by `alter`.
/// fails the test.
/// What a fresh session says of `bytes`: `Ok` if it loads them, else the refusal's words. A panic
fn a_boxs_run_lengthened_to_five_parts_is_refused() {
fn a_systems_run_cut_to_one_part_is_refused() {
fn each_altered(
fn encoded(src: &str) -> Vec<u8> {
fn loaded(bytes: &[u8]) -> Result<(), String> {
use antt_elab::session::kernel::core_session;
use antt_terms::globals::ItemRef;
use antt_text::binary::tag;
use antt_text::{Item, Pool, Schedule};
}
}
}
}
}
