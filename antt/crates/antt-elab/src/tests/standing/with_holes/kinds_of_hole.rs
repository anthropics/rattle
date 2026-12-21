// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Every kind of hole under every kind of reader; a hole that is dug, filled and dug again; a plug-in's module over a hole.

use super::*;

// ------------------------------------------------------------------------------------------------ every kind of hole, and every road to it

/// What stands before each kind of hole in its module.
const BASE: &str =
    "pub data N : Type 0 where\n  zero : N\n  suc : N → N\n\npub good : N\ngood = zero\n\n";

/// A kind of hole: its name here; the declarations that have it, which follow [`BASE`] in the module `H`; the name that its readers take from `H`; a type and a term that mention that
/// name, in which `@` stands for the way to `H`'s names; whether under the flag the declaration stands in by its signature; and whether its module can then have a checked file. (A probe keeps an
/// error as data, which no file holds: its declaration is elaborated again in every run.)
type Kind = (
    &'static str,
    &'static str,
    &'static str,
    &'static str,
    &'static str,
    bool,
    bool,
);

const KINDS: [Kind; 7] = [
    ("a-body", "pub f : N\nf = ?\n", "f", "@N", "@f", true, true),
    (
        "a-signature",
        "pub f : ?\nf = zero\n",
        "f",
        "@N",
        "@f",
        false,
        false,
    ),
    (
        "a-probe",
        "pub f : N\nf = {! zero !}\n",
        "f",
        "@N",
        "@f",
        true,
        false,
    ),
    (
        "a-where-function",
        "pub f : N\nf = g\n  where\n    g : N\n    g = ?\n",
        "f",
        "@N",
        "@f",
        true,
        true,
    ),
    (
        "a-data-type",
        "pub data T : Type 0 where\n  c : ? → T\n",
        "T",
        "@T → @T",
        "λ t. t",
        false,
        false,
    ),
    (
        "a-record",
        "pub record T : Type 0 where\n  pub x : ?\n",
        "T",
        "@T → @T",
        "λ t. t",
        false,
        false,
    ),
    // (without the flag `h` is skipped; under it `h` rests on the hole)
    (
        "a-skip-behind-it",
        "pub f : N\nf = ?\n\npub h : N\nh = f\n",
        "f",
        "@N",
        "@f",
        true,
        true,
    ),
];

/// The module with the hole, and its readers. Six read what is admitted of it and rest on no hole: by a `use` line, by a path alone, by a `pub use`, through that one, by the type of a value of
/// that one, and by the type of that. Five mention what has the hole, by the same roads.
fn readers_of((_, holed, name, ty, term, ..): Kind) -> Vec<(&'static str, String)> {
    let by = |way: &str, text: &str| text.replace('@', way);
    vec![
        ("H", format!("{BASE}{holed}")),
        (
            "ByUse",
            "from H use N, good\n\npub u : N\nu = good\n".into(),
        ),
        ("ByPath", "pub p : H.N\np = H.good\n".into()),
        (
            "Passes",
            "pub from H use N, good\n\npub m : N\nm = good\n".into(),
        ),
        (
            "Chain",
            "from Passes use N, good\n\npub r : N\nr = good\n".into(),
        ),
        (
            "ByType",
            "from Passes use m\n\npub t : Id _ m m\nt = refl\n".into(),
        ),
        (
            "ByTypeAbove",
            "from ByType use t\n\npub c : Id _ t t\nc = refl\n".into(),
        ),
        (
            "OnUse",
            format!(
                "from H use N, {name}\n\npub x : {}\nx = {}\n",
                by("", ty),
                by("", term)
            ),
        ),
        (
            "OnPath",
            format!("pub y : {}\ny = {}\n", by("H.", ty), by("H.", term)),
        ),
        (
            "OnPasses",
            format!(
                "pub from H use N, {name}\n\npub k : {}\nk = {}\n",
                by("", ty),
                by("", term)
            ),
        ),
        (
            "OnChain",
            format!(
                "from OnPasses use N, {name}\n\npub l : {}\nl = {}\n",
                by("", ty),
                by("", term)
            ),
        ),
        (
            "OnType",
            "from OnPasses use k\n\npub v : Id _ k k\nv = refl\n".into(),
        ),
    ]
}

/// SEVEN KINDS OF HOLE, each with readers on every road: a body, a signature, a probe, a `where` function, a data type, a record, and a hole with a declaration behind it that rests on it. Runs
/// without the flag and under it, a comment in the module with the hole, and more of both. [`World::run_under`] holds each run to the road without the records and to a fresh run, row by row. The
/// test itself sees to it that a hole is told in every run under the flag; and, for the kinds of which the module can be filed there, that in a run under the flag which follows another with
/// nothing edited between them EVERY root stands.
#[test]
fn readers_over_every_kind_of_hole_say_what_a_fresh_run_says() {
    for kind in KINDS {
        for layout in LAYOUTS {
            let texts = readers_of(kind);
            let texts: Vec<(&str, &str)> = texts.iter().map(|(n, t)| (*n, &t[..])).collect();
            let roots: Vec<&str> = texts.iter().map(|(name, _)| *name).collect();
            let mut w = world(kind.0, layout, &texts);
            let mut last_was_flagged = false;
            for (step, act) in "ppfffpf#ffppff".chars().enumerate() {
                let at = format!("{}, {layout:?}, step {step}", kind.0);
                match act {
                    'p' => {
                        let c = w.run_under(&roots, plainly);
                        assert!(
                            !verdict(&c).builds(),
                            "{at}: without the flag a hole is a refusal"
                        );
                    }
                    'f' => {
                        let c = w.run_under(&roots, allow_holes);
                        let h = c.module("H").expect("reported");
                        assert!(h.hole_counts().goals > 0, "{at}: no hole is told");
                        if kind.5 {
                            assert_eq!(verdict(&c), Verdict::AcceptedWithHoles, "{at}");
                            assert_eq!(assumed(&c), ["H.f"], "{at}");
                        }
                        if kind.6 && last_was_flagged {
                            assert_eq!(told(&c), all(&roots, Stands), "{at}");
                        }
                    }
                    _ => w.set("H", &commented(texts[0].1)),
                }
                last_was_flagged = act == 'f';
            }
        }
    }
}

// ------------------------------------------------------------------------------------------------ dug, filled, dug again

/// A HOLE IS DUG, FILLED, AND DUG AGAIN, under roots that stand. The deep mark of all that reaches the module moves with its text. So after each edit the module is made, what reaches it is visited,
/// and the run tells of the hole, or of none; the line of the filled module has lost its rows, and so have those above it. From the run after that all stand again. With runs without the flag between
/// them too, which go by their own record.
#[test]
fn a_hole_that_is_dug_filled_and_dug_again_is_told_as_a_fresh_run_tells_it() {
    let filled = H.replace("f = ?", "f = zero");
    for layout in LAYOUTS {
        for plain_runs_between in [false, true] {
            let test = format!("dug-{plain_runs_between}");
