// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Other limits, `mod` lines that change, other sets of roots, whole libraries and projects.

use super::*;

/// Under `--allow-holes`, and a limit of `N` steps for each task.
fn holes_and_steps<const N: u64>(opts: CheckOptions) -> CheckOptions {
    let limits = antt_terms::store::Limits {
        max_steps: N,
        ..opts.limits
    };
    allow_holes(CheckOptions { limits, ..opts })
}

/// Under `--allow-holes`, and a step limit that is one step higher.
fn holes_and_more_steps(opts: CheckOptions) -> CheckOptions {
    allow_holes(more_steps(opts))
}

/// THE LIMITS stand under every line of the flag's record too, and under the plain lines that a run under the flag goes by. A run under the flag with other limits, over a directory in which all
/// stands: nothing stands. So under a limit that is one step higher, where all is kept; and under limits so low that something meets them, where the run says what a fresh run under those
/// limits says. The runs under the first limits that follow find their way back: all stands again after two of them at most, and the hole is told throughout.
#[test]
fn under_other_limits_nothing_stands_under_the_flag_either() {
    let proof = "from H use N, zero, suc\n\nabbrev pub plus : N → N → N\nplus zero m = m\nplus (suc n) m = suc (plus n m)\n\npub four : Id N (plus (suc (suc zero)) (suc (suc zero))) (suc (suc (suc (suc zero))))\nfour = refl\n";
    let texts = [("H", H), ("U", U), ("W", W), ("Proof", proof)];
    let roots = ["H", "U", "W", "Proof"];
    for layout in LAYOUTS {
        for plain_first in [false, true] {
            let w = world(&format!("limits-{plain_first}"), layout, &texts);
            if plain_first {
                w.run(&roots);
                w.run(&roots);
            }
            w.settle_under(&roots, allow_holes);
            let lower: [Under; 4] = [
                holes_and_more_steps,
                holes_and_steps::<200>,
                holes_and_steps::<40>,
                holes_and_steps::<8>,
            ];
            for (nth, under) in lower.into_iter().enumerate() {
                let said = told(&w.run_under(&roots, under));
                assert!(
                    said.iter().all(|(_, how)| !stands(*how)),
                    "{layout:?}, limit {nth}: {said:?}"
                );
                w.run_under(&roots, under);
                let c = w.run_under(&roots, allow_holes);
                assert!(
                    told(&c).iter().all(|(_, how)| !stands(*how)),
                    "{layout:?}, back from limit {nth}: {:?}",
                    told(&c)
                );
                assert_eq!(assumed(&c), ["H.f"], "{layout:?}, back from limit {nth}");
                w.settle_under(&roots, allow_holes);
            }
        }
    }
}

/// EDITS TO `mod` LINES under the flag. A parent declares two children and passes on the names of one of them; each child has an `a`, and that of the second is a hole. A reader names `P.a`. As the parent's
/// lines change, the reader comes to rest on the hole and ceases to: it is unseated each time, and told as a fresh run tells it. A child that is no longer declared, or is private, and comes back.
#[test]
fn a_mod_line_that_changes_unseats_what_walks_through_it_under_the_flag_too() {
    let one = "pub mod One\npub mod Two\npub from P.One use *\n";
    let two = "pub mod One\npub mod Two\npub from P.Two use *\n";
    let shut = "pub mod One\nmod Two\npub from P.One use *\n";
    let lone = "pub mod One\npub from P.One use *\n";
    let proved = "from T use N, zero\n\npub a : N\na = zero\n";
    let holed = "from T use N\n\npub a : N\na = ?\n";
    let texts = [
        (
            "T",
            "pub data N : Type 0 where\n  zero : N\n  suc : N → N\n",
        ),
        ("P", one),
        ("P.One", proved),
        ("P.Two", holed),
        ("Reader", "from T use N\n\npub r : N\nr = P.a\n"),
        (
            "Inside",
            "from T use N\nfrom P.Two use a\n\npub i : N\ni = a\n",
        ),
    ];
    let every = texts.map(|(name, _)| name);
    for layout in LAYOUTS {
        let mut w = world("mod-lines", layout, &texts);
        w.run_under(&every, allow_holes);
        for (step, parent) in [one, two, one, shut, two, lone, two, shut, one]
            .into_iter()
            .enumerate()
        {
            w.set("P", parent);
            // (a child that is not declared is no module of the tree: it is not asked for)
            let roots: Vec<&str> = (every.into_iter())
                .filter(|name| parent != lone || !["P.Two", "Inside"].contains(name))
                .collect();
            for run in 1..=3 {
                let c = w.run_under(&roots, allow_holes);
                let rests: Vec<&String> = (row(&c, "Reader", "r").into_iter())
                    .flat_map(|d| &d.depends_on_holes)
                    .collect();
                let wanted: &[&str] = if parent == two { &["P.Two.a"] } else { &[] };
                assert_eq!(rests, wanted, "{layout:?}, step {step}, run {run}");
                if run == 3 && parent != shut {
                    let said = told(&c);
                    assert!(
                        said.len() == roots.len() && said.iter().all(|(_, how)| *how == Stands),
