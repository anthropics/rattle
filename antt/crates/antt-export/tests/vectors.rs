
















                .enumerate())
                .iter()
                .zip(file::messages::<Vec<u8>>(&g, l.item))
            (l.digests
            .collect::<Vec<_>>()
            .map(|(k, (d, m))| format!("{} {k} {} {}\n", l.name, d.to_hex(), hex(&m)))
         ANTT_EXPORT_WRITE_VECTORS=1."
         readers of docs/export-format.md, and write the file again by running this test with \
         tests/vectors.rs are read as, was changed on purpose, every digest has moved: tell the \
        "four definitions, five declarations"
        "tests/{name} is no longer what is written. If the kernel's encoding, or what the texts in \
        "the text's own items are to show a node met twice"
        .collect();
        .flat_map(|l| {
        .join("tests")
        .join(name);
        4 * 2 + 5,
        lines.len(),
        now == pinned,
        read.back_references > prelude.back_references,
        std::fs::write(&path, now).expect("writable");
        })
    );
    );
    );
    assert!(
    assert!(
    assert_eq!(
    bytes.iter().map(|b| format!("{b:02x}")).collect()
    if std::env::var_os("ANTT_EXPORT_WRITE_VECTORS").is_some() {
    let bytes = common::written(&session());
    let g = session();
    let lines: Vec<String> = (lister::list(&g).iter().skip(prelude))
    let lines: Vec<String> = bytes.chunks(64).map(|c| hex(c) + "\n").collect();
    let mut s = core_session(antt_terms::StackBudget::UNLIMITED);
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
    let pinned = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("tests/{name}: {e}"));
    let prelude = common::reader::read(&prelude, "a build", "a test");
    let prelude = common::written(&antt_terms::Globals::on(antt_terms::StackBudget::UNLIMITED));
    let prelude = lister::list(&antt_terms::Globals::on(antt_terms::StackBudget::UNLIMITED)).len();
    let read = common::reader::read(&bytes, "a build", "a test");
    pinned("vectors.file.txt", &lines.concat());
    pinned("vectors.txt", &lines.concat());
    s.into_globals()
    s.load(TEXT).expect("all are admitted");
    }
  base : S¹
  f : A
  loop : (i : 𝕀) → S¹ [i = 0 ↦ base | i = 1 ↦ base]
  pt : D
  sq : (i j : 𝕀) → D [i = 0 ↦ pt | i = j ↦ pt]
  suc : ℕ → ℕ
  vcons : (m : ℕ) → A → Vec A m → Vec A (suc m)
  vnil : Vec A zero
  zero : ℕ
";
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! reader (`docs/export-format.md`, "Vectors").
//! Small items with their messages and digests written out, and one whole file, for whoever writes a
/// a projection; a declared record; an indexed family with a recursive field; path constructors with
/// Between them: level parameters and level arguments; a structural record type, a record term and
/// between them: the item's name, the message's number, the digest, the message; the last two in
/// Compare `now` with the pinned file `name`, or write it under `ANTT_EXPORT_WRITE_VECTORS`.
/// Each message of each item of the text above, one line per message, four fields with one space
/// faces `i = ε` and `i = j`; and, in `Vec`'s message, a node that is met twice.
/// header's two strings are "a build" and "a test".
/// hexadecimal.
/// The whole file of that session, the prelude's items first, in hexadecimal, 64 bytes to a line. Its
at1 : (A : Type 1) → A → A
at1 = λ A x. id {0} A x
const TEXT: &str = "\
data D : Type 0 where
data S¹ : Type 0 where
data Vec (A : Type 0) : ℕ → Type 0 where
data ℕ : Type 0 where
first : ℕ → ℕ
first = λ n. (pair n zero).fst
fn hex(bytes: &[u8]) -> String {
fn pinned(name: &str, now: &str) {
fn session() -> antt_terms::Globals {
fn the_messages_are_as_pinned() {
fn the_whole_file_is_as_pinned() {
id = λ A x. x
id {α} : (A : Type (α + 1)) → A → A
mod common;
pair : (x y : ℕ) → {fst : ℕ; snd : ℕ}
pair = λ x y. record {fst = x; snd = y}
record R {α} (A : Type α) : Type α where
use antt_elab::session::kernel::core_session;
use antt_export::{file, lister};
}
}
}
}
}
