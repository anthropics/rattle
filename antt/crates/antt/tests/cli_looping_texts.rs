// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Norell's loop, three ways, through the built binary. In each, a cast is let through only by a comparison that waits for a blank.
//! Until a term that waits was stood for (spec §5.3 "A term waits for its type") antt computed with the casts,
//! the evaluation did not end, and the text was refused at a limit. Now nothing computes with them, and
//! the blanks are asked for. A small step limit stays, so that a text that loops again is seen at once.
//! What was built against such rings is reached by no test through the binary since.
//!
//! And a cofibration that definitions double with each link: small as a graph, exponential as a tree.

mod common;

use std::path::PathBuf;
use std::process::Command;
use std::time::{Duration, Instant};

/// `antt check --step-limit 2000` on `src`.
fn check(tag: &str, flags: &[&str], src: &str) -> (Option<i32>, String) {
    let flags = [&["check", "--step-limit", "2000"], flags].concat();
    antt(tag, &flags, src, &[])
}

/// antt's exit code and output within 1 GiB, or a panic if it has not ended after a minute.
fn antt(tag: &str, command: &[&str], src: &str, name: &[&str]) -> (Option<i32>, String) {
    let dir = option_env!("CARGO_TARGET_TMPDIR")
        .map_or_else(std::env::temp_dir, PathBuf::from)
        .join(format!("antt-test-looping-{tag}-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    common::scratch_project(&dir);
    let file = dir.join("Loop.antt");
    common::write(&file, src).unwrap();
    let sink = std::fs::File::create(dir.join("out")).unwrap();
    let mut child = Command::new(common::antt_program())
        .args(command)
        .args(["--no-cache", "--process-memory", "1GiB"])
        .arg(&file)
        .args(name)
        .stdout(sink.try_clone().unwrap())
        .stderr(sink)
        .spawn()
        .expect("antt runs");
    let started = Instant::now();
    let status = loop {
        if let Some(status) = child.try_wait().unwrap() {
            break status;
        }
        if started.elapsed() > Duration::from_secs(60) {
            child.kill().unwrap();
            panic!("{tag}: no end after a minute");
        }
        std::thread::sleep(Duration::from_millis(20));
    };
    let out = std::fs::read_to_string(dir.join("out")).unwrap();
    std::fs::remove_dir_all(&dir).ok();
    (status.code(), out)
}

/// `bad` is left with its two blanks undetermined, no limit is met, nothing is called antt's fault, and the `admitted` others stand.
fn asked_for_its_blanks(code: Option<i32>, out: &str, admitted: usize) {
    assert_eq!(code, Some(1), "{out}");
    assert_eq!(
        out.matches(" in `bad`: `_` was not determined").count(),
        2,
        "{out}"
    );
    for not_said in ["ResourceLimit", "at fault", "internal"] {
        assert!(!out.contains(not_said), "{not_said}: {out}");
    }
    let summed = format!(
        "{admitted} declaration(s) admitted, 0 rejected, 0 with holes, 1 with undetermined implicits"
    );
    assert!(out.contains(&summed), "{out}");
}

/// Norell's loop, `om (u om)` with `om x = c x x`, where the cast behind `c` and `u` is a blank that a
/// path's boundary solves. So the glued nodes that the loop ties into a ring are headed by a solved
/// metavariable, and the unifier looks through such nodes in a loop of its own.
/// That was so while antt computed with the casts.
#[test]
fn no_ring_of_nodes_headed_by_a_solved_blank_is_tied() {
    let (code, out) = check(
        "solved-blank",
        &[],
        "data X : Type 0 where\n  x0 : X\n\ndata ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n\
         abbrev Path : (A : Type 0) → A → A → Type 0\n\
         Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\n\
         abbrev PathC : (a b : (F : ℕ → Type 0) → F zero → F zero) → Type 1\n\
         PathC a b = (i : 𝕀) → ((F : ℕ → Type 0) → F zero → F zero) [ i = 0 ↦ a | i = 1 ↦ b ]\n\n\
         abbrev before : X\nbefore = x0\n\nabbrev bad : X\n\
         bad = let co : (F : ℕ → Type 0) → F zero → F zero = _ in \
         let e : PathC co (λ F x. x) = (λ k F x. x) in \
         let c : X → X → X = (λ x. co _ x) in let u : (X → X) → X = (λ f. co _ f) in \
         let om : X → X = (λ x. c x x) in let p : Path X (om (u om)) x0 = (λ k. x0) in x0\n\n\
         abbrev after : X\nafter = x0\n",
    );
    asked_for_its_blanks(code, &out, 6);
}

/// Norell's loop at the native numerals, with `om x = (c x x) +ᴺ 1`. The node that adds arguments to a
/// bound operation is marked as being unfolded, the operation looks strictly at its arguments, and
/// the remembered call answers with the node itself. That was so while antt computed with the casts.
#[test]
fn no_ring_through_a_native_operation_is_tied() {
    let (code, out) = check(
        "native",
        &["--allow-native-ext", "nat"],
        "from Prim.Native.Nat use ℕ as ℕᴺ, ◌+◌ as ◌+ᴺ◌\n\n\
         pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n\
         abbrev pub Path : (A : Type 0) → A → A → Type 0\n\
         Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\n\
         abbrev pub coerce : (F : ℕ → Type 0) → F zero → F zero\ncoerce F x = x\n\n\
         abbrev pub bad : ℕᴺ\n\
         bad = let c : ℕᴺ → ℕᴺ → ℕᴺ = (λ x. coerce _ x) in \
         let u : (ℕᴺ → ℕᴺ) → ℕᴺ = (λ f. coerce _ f) in \
         let om : ℕᴺ → ℕᴺ = (λ x. (c x x) +ᴺ 1) in \
         let p : Path ℕᴺ (om (u om)) 0 = (λ k. 0) in 0\n\n\
         abbrev pub after : ℕᴺ\nafter = 4\n",
    );
    asked_for_its_blanks(code, &out, 4);
}

