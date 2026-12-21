






            "antt-cli-module-blocks-{test}-{}",
            "open",
            "record Box : Type 0 where\n  val : ℕ\n\nmod _ (b : Box) where\n  open b use val\n",
            common::num_before(&said, " declaration(s) admitted"),
            common::num_before(&said, " rejected")
            std::process::id()
        "5:1",
        "8:1",
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n{block}\nabbrev after : ℕ\nafter = zero\n"
        "{said}"
        "{}{}",
        (
        (Some(admitted), Some(0)),
        ));
        ),
        ),
        .args(["check", "--no-cache", "F.antt"])
        .current_dir(&dir)
        .expect("antt runs");
        .join(format!(
        .map_or_else(std::env::temp_dir, PathBuf::from)
        .output()
        2,
        3,
        checked(
        checked("fixity", "mod _ (◌+◌ : ℕ → ℕ → ℕ) where\n  infixl 6 ◌+◌\n"),
        format!("F.antt:{place}: Scope: this `mod _` block has parameters, but it holds no");
        String::from_utf8_lossy(&out.stderr)
        String::from_utf8_lossy(&out.stdout),
    (out.status.code(), said)
    );
    );
    );
    );
    );
    // (ℕ, `Box` and `after` are admitted)
    assert!(said.contains(&refusal), "no `{refusal}` in: {said}");
    assert_eq!(
    assert_eq!(code, Some(1), "{said}");
    common::scratch_project(&dir);
    common::write(dir.join("F.antt"), text).expect("a file");
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let dir = option_env!("CARGO_TARGET_TMPDIR")
    let out = Command::new(common::antt_program())
    let refusal =
    let said = format!(
    let text = format!(
    refused_at(
    refused_at(
    std::fs::create_dir_all(&dir).expect("a directory");
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! (docs/elaborator/s4-bidirectional-rules.md, "`mod _ {ℓ̄} (Γ) where`"). The parameters here are
//! `antt check` refuses a `mod _` block that has parameters and declares nothing, also when it
//! in antt-elab's test `a_module_block_with_parameters_that_declares_nothing_is_refused`.
//! is not empty: an `open` and a fixity line declare nothing
//! well typed. Empty and nested blocks, ill-typed parameters and the blocks that are accepted are
/// `antt check`'s exit code, and what it prints, for ℕ, then `block`, then one more declaration.
/// declarations are admitted.
/// The block at `place` (line:column) is refused, and the file goes on: its `admitted` other
fn a_block_that_only_opens_a_record_is_refused() {
fn a_block_with_a_well_typed_parameter_and_only_a_fixity_line_is_refused() {
fn checked(test: &str, block: &str) -> (Option<i32>, String) {
fn refused_at(place: &str, admitted: usize, (code, said): (Option<i32>, String)) {
mod common;
use std::path::PathBuf;
use std::process::Command;
}
}
}
}
