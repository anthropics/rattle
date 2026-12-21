// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What elaboration holds at once is in proportion to a chain of waiting comparisons, not to its
//! square. In a chain each comparison waits for a blank (`_`, a metavariable), and its
//! re-run solves the next one's blank, so the re-runs nest as deep as the chain is long, under as
//! many `let`s. A list as long as the context, kept in each postponed comparison or held by whatever
//! wakes what waited, then costs the square of the chain's length in memory.
//! (No cap on level metavariables bounds that nest, and no chain through
//! the level solver has been written: that one is not measured.) Each chain is checked in a process of its own, whose
//! high-water mark of resident memory is then the chain's. The mark is read from `/proc`, so this is
//! a test on Linux alone.
#![cfg(target_os = "linux")]

/// A chain, as templates in which `#` stands for a link's number k and `@` for k + 1.
struct Chain {
    /// where the re-runs are woken
    name: &'static str,
    /// the shorter of the two lengths at which it is measured
    length: usize,
    /// the declarations after [`HEAD`], `test`'s signature, and its left-hand side
    head: &'static str,
    /// the `let`s: one of the first for each k up to n + 1, then one of the second for each k up to n
    lets: [&'static str; 2],
    /// what stands round the items
    round: [&'static str; 2],
    /// the items: the links, for each k up to n; what sets the chain off; what settles the blanks
    /// that are left, for each k up to n, and for n + 1
    items: [&'static [&'static str]; 4],
}

const HEAD: &str = "data B : Type 0 where\n  tt ff : B\n\ndata N : Type 0 where\n  ze : N\n\n\
    data Eq (A : Type 0) (x : A) : A → Type 0 where\n  rfl : Eq A x x\n\n\
    data Q (b : B) : Type 0 where\n  mk : Q b\n\n";

/// For the chains whose link k has two comparisons. `selW a# … ≡ …` is stuck on blank `a#`, and its
/// re-run does something to blank `h#`. That wakes `a@ ≡ w (h# (g y))`, which waited for `h#` and now
/// solves `a@`.
const W: &str = "data W : Type 0 where\n  w : B → W\n\nabbrev selW : W → B → B\nselW (w b) x = x\n\n\
    abbrev test : (needW : (a : W) (c d : B) → Eq B (selW a c) d → N) (eqW : (a b : W) → Eq W a b → N)\n  \
    (eqB : (c d : B) → Eq B c d → N) (g : B → B) (forget : (b : B) → Q b → B)\n  \
    (lam : (B → N) → N) (two : N → N → N) → N\ntest needW eqW eqB g forget lam two = ";

const CHAINS: [Chain; 5] = [
    // `sel c# c@ ≡ tt` is stuck on blank `c#`, and its re-run solves `c@`
    Chain {
        name: "at the end of a solve",
        length: 4096,
        head: "abbrev sel : B → B → B\nsel tt x = x\nsel ff x = x\n\n\
            abbrev test : (need : (a c : B) → Eq B (sel a c) tt → N)\n  \
            (isQ : (b : B) → Q b → N) (q : Q tt) (two : N → N → N) → N\ntest need isQ q two = ",
        lets: ["let c# : B = _ in ", ""],
        round: ["", ""],
        items: [&["need c# c@ rfl"], &["isQ c1 q"], &[], &[]],
    },
    // the re-run is `g (h# y) ≡ m#`, and y is not in `m#`'s scope: `h#` is pruned
    Chain {
        name: "after a round of prunings",
        length: 2048,
        head: W,
        lets: [
            "let a# : W = _ in let m# : B = _ in ",
            "let h# : B → B = λ z. _ in ",
        ],
        round: ["lam (λ y. ", ")"],
        items: [
            &["needW a# (g (h# y)) m# rfl", "eqW a@ (w (h# (g y))) rfl"],
            &["eqW a1 (w tt) rfl"],
            &["eqB m# (g tt) rfl"],
            &["eqB m# tt rfl"],
        ],
    },
    // as the last, but a second pruning, of `r#`, is refused: its type would name what is dropped
    Chain {
        name: "after a pruning that is refused",
        length: 2048,
        head: W,
        lets: [
            "let a# : W = _ in let m# : B = _ in ",
            "let h# : B → B = λ z. _ in let r# : (z : B) → Q (h# z) = λ z. _ in ",
        ],
        round: ["lam (λ y. ", ")"],
        items: [
            &[
                "needW a# (forget (h# y) (r# y)) m# rfl",
                "eqW a@ (w (h# (g y))) rfl",
            ],
            &["eqW a1 (w tt) rfl"],
            &["eqB m# (forget tt mk) rfl"],
            &["eqB m# tt rfl"],
        ],
    },
    // the re-run is `h# y ≡ h# v`: one blank at two spines, pruned where they differ
    Chain {
        name: "after two spines are intersected",
        length: 2048,
        head: W,
        lets: ["let a# : W = _ in ", "let h# : B → B = λ z. _ in "],
        round: ["lam (λ y. lam (λ v. ", "))"],
        items: [
            &["needW a# (h# y) (h# v) rfl", "eqW a@ (w (h# (g y))) rfl"],
            &["eqW a1 (w tt) rfl"],
            &["eqB (h# tt) tt rfl"],
            &[],
        ],
    },
    // as [`W`], with U, a record type that has no fields, in B's place. The re-run is `h# y ≡ e` at U:
    // `h#` is split into its fields
    Chain {
        name: "after a blank is split into its fields",
        length: 2048,
        head: "record U : Type 0 where\n\ndata W : Type 0 where\n  wu : U → W\n\n\
            abbrev selW : W → W → W\nselW (wu b) x = x\n\n\
            abbrev test : (needW : (a c d : W) → Eq W (selW a c) d → N) (eqW : (a b : W) → Eq W a b → N)\n  \
            (g : B → B) (e : U) (lam : (B → N) → N) (two : N → N → N) → N\n\
            test needW eqW g e lam two = ",
        lets: ["let a# : W = _ in ", "let h# : B → U = λ z. _ in "],
        round: ["lam (λ y. ", ")"],
        items: [
            &[
                "needW a# (wu (h# y)) (wu e) rfl",
