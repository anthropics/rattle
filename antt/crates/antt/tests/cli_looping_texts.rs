



















            "abbrev D{k} : {OVER} → Type 0\nD{k} B x G α β = D{} B x G {by}\n\n",
            "y : (B : Type 0) {{x : B}} {g} (F : 𝔽 → Type 0) (α : 𝔽) → ((β : 𝔽) → T16 B x G β F α) → Type 0\ny B G F α p = B\n"
            break status;
            child.kill().unwrap();
            k - 1
            panic!("{tag}: no end after a minute");
         abbrev after : X\nafter = x0\n",
         abbrev after : X\nafter = x0\n",
         abbrev bad : X\n\
         abbrev before : X\nbefore = x0\n\nabbrev bad : X\n\
         abbrev Path : (A : Type 0) → A → A → Type 0\n\
         abbrev Path : (A : Type 0) → A → A → Type 0\n\
         abbrev PathC : (a b : (F : ℕ → Type 0) → F zero → F zero) → Type 1\n\
         abbrev pub after : ℕᴺ\nafter = 4\n",
         abbrev pub bad : ℕᴺ\n\
         abbrev pub coerce : (F : ℕ → Type 0) → F zero → F zero\ncoerce F x = x\n\n\
         abbrev pub Path : (A : Type 0) → A → A → Type 0\n\
         bad = let c : ℕᴺ → ℕᴺ → ℕᴺ = (λ x. coerce _ x) in \
         bad = let co : (F : ℕ → Type 0) → F zero → F zero = (λ F x. x) in \
         bad = let co : (F : ℕ → Type 0) → F zero → F zero = _ in \
         let c : X → X → X = (λ x. co _ x) in let u : (X → X) → X = (λ f. co _ f) in \
         let c : X → X → X → X = (λ x. co _ x) in let u : (X → X) → X = (λ f. co _ f) in \
         let e : PathC co (λ F x. x) = (λ k F x. x) in \
         let om : X → X = (λ x. c x x) in let p : Path X (om (u om)) x0 = (λ k. x0) in x0\n\n\
         let om : X → X = (λ x. let y : X = c x x x0 in y) in \
         let om : ℕᴺ → ℕᴺ = (λ x. (c x x) +ᴺ 1) in \
         let p : Path X (om (u om)) x0 = (λ k. x0) in x0\n\n\
         let p : Path ℕᴺ (om (u om)) 0 = (λ k. 0) in 0\n\n\
         let u : (ℕᴺ → ℕᴺ) → ℕᴺ = (λ f. coerce _ f) in \
         Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\n\
         Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\n\
         Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\n\
         PathC a b = (i : 𝕀) → ((F : ℕ → Type 0) → F zero → F zero) [ i = 0 ↦ a | i = 1 ↦ b ]\n\n\
         pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n\
        "data Bx (A : Type 0) : Type 0 where\n  bx : A → Bx A\n
        "data X : Type 0 where\n  x0 : X\n\ndata ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n\
        "data X : Type 0 where\n  x0 : X\n\ndata ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n\
        "from Prim.Native.Nat use ℕ as ℕᴺ, ◌+◌ as ◌+ᴺ◌\n\n\
        "native",
        "solved-blank",
        "thunk",
        "y : (B : Type 0) (x : B) (P : B → Type 0) ({names} : 𝔽) → P (hcom 0 1 x [ {face} ↦ _. x ]) → P x\ny B x P {names} u = u\n"
        "{admitted} declaration(s) admitted, 0 rejected, 0 with holes, 1 with undetermined implicits"
        "{out}"
        "{out}"
        "{out}"
        &["--allow-native-ext", "nat"],
        &[],
        &[],
        )
        );
        + "abbrev C : Type 0 → 𝔽 → Type 0\nC B α = hcom 0 1 B [ α ↦ _. B ]\n
        + "y : (B : Type 0) {x : B} (G : (φ : 𝔽) → ([ φ ] → B) → Type 0) → ((α β : 𝔽) → D B x G α β) → Type 0\ny B G p = B\n";
        + &format!(
        + &format!("abbrev y : {OVER} → D B x G α β → Type 0\ny B x G α β p = ty p\n");
        + &format!("y : {OVER} → B → D B x G α β\ny B x G α β u = u\n");
        + &format!("y : {OVER} → D B x G α β → Type 0\ny B x G α β p = ty p\n");
        .arg(&file)
        .args(["--no-cache", "--process-memory", "1GiB"])
        .args(command)
        .args(name)
        .expect("antt runs");
        .join(format!("antt-test-looping-{tag}-{}", std::process::id()));
        .map_or_else(std::env::temp_dir, PathBuf::from)
        .spawn()
        .stderr(sink)
        .stdout(sink.try_clone().unwrap())
        2,
        assert!(!out.contains(not_said), "{not_said}: {out}");
        format!(
        format!("abbrev T{k} : {over} → Type 0\nT{k} {names} F α = {less} ({less} F) α\n\n")
        if let Some(status) = child.try_wait().unwrap() {
        if started.elapsed() > Duration::from_secs(60) {
        let less = format!("T{} {names}", k - 1);
        out.matches(" in `bad`: `_` was not determined").count(),
        status == Some(1) && out.contains("differ only where"),
        status == Some(3) && out.contains("only a beginning"),
        std::thread::sleep(Duration::from_millis(20));
        String::from_iter((1..=links).map(link))
        }
        }
    (status.code(), out)
    )
    );
    );
    );
    );
    );
    );
    );
    );
    antt(tag, &flags, src, &[])
    asked_for_its_blanks(code, &out, 4);
    asked_for_its_blanks(code, &out, 4);
    asked_for_its_blanks(code, &out, 6);
    assert!(
    assert!(
    assert!(out.contains("hcom 0 1 B ["), "{out}");
    assert!(out.contains(&summed), "{out}");
    assert!(status == Some(0) && out.contains("(long)"), "{out}");
    assert!(status == Some(1) && out.contains("TypeMismatch"), "{out}");
    assert!(status == Some(1) && out.contains("TypeMismatch"), "{out}");
    assert!(status == Some(3) && out.contains("ResourceLimit"), "{out}");
    assert_eq!(
    assert_eq!(code, Some(1), "{out}");
    assert_eq!(status, Some(0), "{out}");
    common::scratch_project(&dir);
    common::write(&file, src).unwrap();
    for not_said in ["ResourceLimit", "at fault", "internal"] {
    format!(
    format!("abbrev T0 : {over} → Type 0\nT0 {names} F α = {first}\n\n{links}")
    let (code, out) = check(
    let (code, out) = check(
    let (code, out) = check(
    let (names, face) = (all.join(" "), all.join(" ∧ "));
    let (status, out) = antt("clauses", &["check"], &src, &[]);
    let (status, out) = antt("cut", &["nf"], &src, &["y"]);
    let (status, out) = antt("deep-or", &["check"], &src, &[]);
    let (status, out) = antt("faces", &["check", "--step-limit", "1000000"], &src, &[]);
    let (status, out) = antt("filled", &["info"], &src, &[]);
    let (status, out) = antt("signature", &["check"], &src, &[]);
    let (status, out) = antt("wide", &["check"], &src, &[]);
    let all = Vec::from_iter((0..300).map(|k| format!("a{k}")));
    let dir = option_env!("CARGO_TARGET_TMPDIR")
    let file = dir.join("Loop.antt");
    let flags = [&["check", "--step-limit", "2000"], flags].concat();
    let g = "(G : (φ : 𝔽) → ([ φ ] → B) → Type 0)";
    let link = |k: usize| {
    let link = |k: usize| {
    let links = String::from_iter((1..=16).map(link));
    let mut child = Command::new(common::antt_program())
    let out = std::fs::read_to_string(dir.join("out")).unwrap();
    let over = format!("(B : Type 0) (x : B) {g} (β : 𝔽) (F : 𝔽 → Type 0) (α : 𝔽)");
    let sink = std::fs::File::create(dir.join("out")).unwrap();
    let src = deep("(β : 𝔽) (F : 𝔽 → Type 0) (α : 𝔽)", "β", "F (α ∨ β)")
    let src = deep(&over, "B x G β", "G α x → F (α ∧ β)")
    let src = doubled(12, "hcom 0 1 B [ α ↦ _. B ]", "((α ∨ β) ∧ (β ∨ α)) (β ∨ α)")
    let src = doubled(22, "G α x", BOTH)
    let src = doubled(40, "G α x", BOTH)
    let src = doubled(40, "Path B (hcom 0 1 x [ α ↦ _. x ]) x", BOTH)
    let src = format!(
    let started = Instant::now();
    let status = loop {
    let summed = format!(
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::remove_dir_all(&dir).ok();
    }
    };
    };
    };
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! And a cofibration that definitions double with each link: small as a graph, exponential as a tree.
//! Norell's loop, three ways, through the built binary. In each, a cast is let through only by a comparison that waits for a blank.
//! the blanks are asked for. A small step limit stays, so that a text that loops again is seen at once.
//! the evaluation did not end, and the text was refused at a limit. Now nothing computes with them, and
//! Until a term that waits was stood for (spec §5.3 "A term waits for its type") antt computed with the casts,
//! What was built against such rings is reached by no test through the binary since.
/// `antt check --step-limit 2000` on `src`.
/// `bad` is left with its two blanks undetermined, no limit is met, nothing is called antt's fault, and the `admitted` others stand.
/// `D` is `Bx first` at a face that so many links have doubled.
/// `om x = let y = c x x x0 in y`. The remembered call answers with the thunk that is being forced. That was so while antt computed
/// `T16` puts `first` around itself 2^16 times.
/// antt's exit code and output within 1 GiB, or a panic if it has not ended after a minute.
/// bound operation is marked as being unfolded, the operation looks strictly at its arguments, and
/// metavariable, and the unifier looks through such nodes in a loop of its own.
/// Norell's loop at the native numerals, with `om x = (c x x) +ᴺ 1`. The node that adds arguments to a
/// Norell's loop with the cast a local `let`, so that no glued node stands in the way, and
/// Norell's loop, `om (u om)` with `om x = c x x`, where the cast behind `c` and `u` is a blank that a
/// path's boundary solves. So the glued nodes that the loop ties into a ring are headed by a solved
/// That was so while antt computed with the casts.
/// the remembered call answers with the node itself. That was so while antt computed with the casts.
/// with the casts.
abbrev D : {OVER} → Type 0\nD = D{links}\n\n",
abbrev D0 : {OVER} → Type 0\nD0 B x G α β = Bx ({first})\n\n{}\
abbrev ty : {{A : Type 0}} → Bx A → Type 0\nty {{A}} x = A\n
const BOTH: &str = "(α ∧ β) (β ∧ α)";
const OVER: &str = "(B : Type 0) (x : B) (G : (φ : 𝔽) → ([ φ ] → B) → Type 0) (α β : 𝔽)";
fn a_normal_form_is_cut_inside_a_formula() {
fn a_refusal_lists_each_clause_once() {
fn a_refusal_over_a_deep_disjunction_ends() {
fn a_signature_is_examined_by_the_graph() {
fn antt(tag: &str, command: &[&str], src: &str, name: &[&str]) -> (Option<i32>, String) {
fn asked_for_its_blanks(code: Option<i32>, out: &str, admitted: usize) {
fn check(tag: &str, flags: &[&str], src: &str) -> (Option<i32>, String) {
fn deep(over: &str, names: &str, first: &str) -> String {
fn doubled(links: usize, first: &str, by: &str) -> String {
fn many_deep_faces_of_a_signature_are_paid_for() {
fn no_ring_of_nodes_headed_by_a_solved_blank_is_tied() {
fn no_ring_through_a_native_operation_is_tied() {
fn no_thunk_comes_to_depend_on_itself() {
fn one_wide_clause_keeps_its_words() {
fn what_was_filled_in_is_told_by_the_graph() {
mod common;
use std::path::PathBuf;
use std::process::Command;
use std::time::{Duration, Instant};
y : (B : Type 0) (α β : 𝔽) → B → T16 β (C B) α\ny B α β u = u\n";
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
