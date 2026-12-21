// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Random walks that dig and fill holes.

use super::*;

/// A module of the walk: its name, the lines that stand before its declarations, and its declarations, each with its name, its type and its body.
type WalkedModule = (
    &'static str,
    &'static str,
    &'static [(&'static str, &'static str, &'static str)],
);

/// The modules of the walk: each with the lines that stand before its declarations, and its declarations, each with its type and its body as they are when all is well. There are proofs that read
/// bodies, a path alone, a `pub use`, a data type, an axiom and what rests on it, a declaration that rests on two others, and a parent that passes on the names of one of its children.
const WALKED: [WalkedModule; 15] = [
    // (`instance la` declares an instance named `la`: [`walked_text`]. It is dug and filled like any definition, and `m1` finds it by instance search.)
    (
        "l.La",
        "from l.Ba use N, zero, suc\n\npub record Cl : Type 0 where\n  pub v : N\n\nabbrev pub get : ⦃c : Cl⦄ → N\nget ⦃c⦄ = c.v\n",
        &[("instance la", "Cl", "record { v = zero }")],
    ),
    (
        "l.Ma",
        "from l.Ba use N, zero\nfrom l.La use get, la\n",
        &[("m1", "N", "get"), ("m2", "Id N m1 zero", "refl")],
    ),
    (
        "l.Ba",
        "pub data N : Type 0 where\n  zero : N\n  suc : N → N\n\nabbrev pub pick : N → N → N\npick a b = a\n",
        &[("b1", "N", "zero"), ("b2", "N", "suc b1")],
    ),
    (
        "l.Aa",
        "from l.Ba use N, zero, suc, b1, b2\n",
        &[("a1", "N", "b1"), ("a2", "N", "suc b2")],
    ),
    (
        "l.Ca",
        "from l.Aa use a1, a2\nfrom l.Ba use N, zero, suc\n",
        &[
            ("c1", "N", "a1"),
            ("c2", "N", "suc zero"),
            ("c3", "Id N a1 zero", "refl"),
        ],
    ),
    (
        "l.Da",
        "from l.Ba use N, zero, suc, b2\nfrom l.Ca use c1\n",
        &[("d1", "N", "c1"), ("d2", "N", "b2")],
    ),
    // (its data type is written by the walk: [`walked_text`])
    (
        "l.Ea",
        "from l.Ba use N, zero, suc\n",
        &[("e1", "N", "l.Aa.a2"), ("e2", "N", "zero")],
    ),
    (
        "l.Fa",
        "pub from l.Aa use a1, a2\nfrom l.Ba use N, zero, suc\n",
        &[("f1", "N", "a1"), ("f2", "N", "suc zero")],
    ),
    (
        "l.Ga",
        "from l.Fa use a2, f1\nfrom l.Ba use N, zero, suc\nfrom l.Ea use T, t\n",
        &[
            ("g1", "N", "a2"),
            ("g2", "N", "f1"),
            ("g3", "Id N a2 (suc (suc zero))", "refl"),
            ("g4", "T", "t zero"),
        ],
    ),
    (
        "l.Ha",
        "from l.Da use d1, d2\nfrom l.Ga use g1\nfrom l.Ba use N, zero, suc, pick\nfrom l.Ia use i2\n",
        &[
            ("h1", "N", "d1"),
            ("h2", "N", "g1"),
            ("h3", "N", "i2"),
            ("h4", "N", "pick d1 i2"),
        ],
    ),
    (
        "l.Ia",
        "from l.Ba use N, zero, suc\n\naxiom pub ax : N\n",
        &[("i1", "N", "zero"), ("i2", "N", "ax")],
    ),
    // (its lines are written by the walk)
    ("l.Pa", "", &[]),
    (
        "l.Pa.One",
        "from l.Ba use N, zero, suc\n",
        &[("a", "N", "zero")],
    ),
    (
        "l.Pa.Two",
        "from l.Ba use N, zero, suc\n",
        &[("a", "N", "suc zero")],
    ),
    (
        "l.Ka",
        "from l.Ba use N, zero, suc\n",
        &[("k1", "N", "l.Pa.a")],
    ),
];

/// The bodies that a declaration of the walk can have in place of its own: a hole, a hole with a name, a probe, a body that is refused, and two other values.
const BODIES: [&str; 6] = ["?", "?h", "{! zero !}", "N", "suc zero", "suc (suc zero)"];

/// The lines that the parent of the walk can have.
const PARENTS: [&str; 3] = [
    "pub mod One\npub mod Two\npub from l.Pa.One use *\n",
    "pub mod One\npub mod Two\npub from l.Pa.Two use *\n",
    "pub mod One\nmod Two\npub from l.Pa.One use *\n",
];

/// Where a walk stands.
struct Walked {
    /// by module and declaration: 0, its own body; else one of [`BODIES`], counted from 1
    body: Vec<Vec<usize>>,
    /// by module and declaration: its type is a hole
    open_type: Vec<Vec<bool>>,
    /// by module: how often its comment has changed
    comment: Vec<usize>,
    /// the argument of the data type's constructor is a hole
    open_data: bool,
    /// which of [`PARENTS`]
    parent: usize,
}

/// The text of the `k`th module of the walk.
fn walked_text(at: &Walked, k: usize) -> String {
    let (name, head, decls) = WALKED[k];
    let mut text = head.to_string();
    match name {
        "l.Ea" => {
            let argument = if at.open_data { "?" } else { "N" };
            text += &format!("\npub data T : Type 0 where\n  t : {argument} → T\n");
        }
        "l.Pa" => text += PARENTS[at.parent],
        _ => {}
    }
    text += "\n";
    if at.comment[k] > 0 {
        text += &format!("-- edit {}\n", at.comment[k]);
    }
    for (d, &(name, ty, body)) in decls.iter().enumerate() {
        let ty = if at.open_type[k][d] { "?" } else { ty };
        let body = match at.body[k][d] {
            0 => body,
            other => BODIES[other - 1],
        };
        let (mark, name) =
            (name.strip_prefix("instance ")).map_or(("", name), |name| ("instance ", name));
        text += &format!("{mark}abbrev pub {name} : {ty}\n{name} = {body}\n\n");
    }
    text
}

/// A WALK OF EDITS AND RUNS, made by a fixed rule. Each step digs a hole (in a body, with a name, as a probe, in a type, in a data type), fills one, fills all,
/// breaks a body, gives it another value, changes a comment or the parent's `mod` lines, or does nothing. Then it checks all the modules or some of them, in some order, under the flag or
/// without it, now and then for a caller that wants the session; mostly twice, with nothing edited between. Now and then one of the records is taken away, or both, or a checked file.
/// [`World::run_under`] holds every run to the road without the records and to a fresh run, row by row, goals and all. The test itself sees to it that the walk has runs under the flag in which a module
/// that states a hole or rests on one stands, runs in which some roots stand and some are visited, and runs in which a hole is told.
#[test]
fn a_walk_that_digs_and_fills_holes_says_what_a_fresh_run_says() {
    for layout in LAYOUTS {
        let met = walk_over_holes(818, 70, layout);
        assert!(
            met.iter().all(|&runs| runs >= 8),
            "{layout:?}: runs under the flag in which a module stood over a hole, in which some stood and some did not, in which a hole was told: {met:?}"
        );
    }
}

/// The same walk from sixteen other starts, each of two hundred steps, in both layouts.
