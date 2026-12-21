







                            "{at}, {run}: {said:?}"
                            if a_root { *how == Stands } else { kept(*how) },
                        "antt-project.json",
                        "{layout:?}, step {step}: {said:?}"
                        );
                        assert!(
                        commented(H)
                        H.to_string()
                        let a_root = whole_project || name.starts_with("app");
                        r#"{"name": "app", "src": "app", "mounts": {"base": "base"}}"#,
                        said.len() == roots.len() && said.iter().all(|(_, how)| *how == Stands),
                    "H",
                    "{layout:?}, back from limit {nth}: {:?}",
                    "{layout:?}, limit {nth}: {said:?}"
                    "{layout:?}, {roots:?}"
                    &if mask % 2 == 0 {
                    (
                    ("app/D.antt", D),
                    ("app/Lib.antt", "pub mod U\npub mod W\npub mod D\n"),
                    ("app/U.antt", rests),
                    ("app/W.antt", beside),
                    ("base/antt-project.json", r#"{"name": "base", "src": "."}"#),
                    ("base/H.antt", H),
                    ("base/Lib.antt", "pub mod H\n"),
                    ),
                    );
                    .collect();
                    .flat_map(|d| &d.depends_on_holes)
                    assert!(
                    assert!(stands(of(&said, "app.U")), "{at}: {said:?}");
                    assert_eq!(of(&said, "app.D"), Stands, "{at}: {said:?}");
                    assumed(&c).contains(&"H.f".to_string()),
                    for (name, how) in &said {
                    let said = held(&w, "after a comment");
                    let said = held(&w, run);
                    let said = told(&c);
                    panic!("{at}, {run}: one row of `x`")
                    said.iter().all(|(_, how)| !stands(*how)),
                    told(&c)
                    told(&c).iter().all(|(_, how)| !stands(*how)),
                    w.set("base/H.antt", &commented(H));
                    }
                    } else {
                    },
                "antt-project.json",
                "app",
                &[
                &format!("holes-dependency-{layout:?}-{whole_project}"),
                );
                );
                );
                );
                .collect();
                .collect();
                .filter(|k| mask & (1 << k) != 0)
                .filter(|name| parent != lone || !["P.Two", "Inside"].contains(name))
                .map(|k| every[k])
                ],
                assert!(
                assert!(
                assert!(
                assert_eq!(assumed(&c), ["base.H.f"], "{at}, {run}");
                assert_eq!(assumed(&c), ["H.f"], "{layout:?}, back from limit {nth}");
                assert_eq!(rests, wanted, "{layout:?}, step {step}, run {run}");
                assert_eq!(x.depends_on_holes, ["base.H.f"], "{at}, {run}");
                false => Texts::Library(project, library),
                for run in ["the next run", "the run after it"] {
                holes_and_more_steps,
                holes_and_steps::<200>,
                holes_and_steps::<40>,
                holes_and_steps::<8>,
                if edited {
                if run == 3 && parent != shut {
                let [x] = row(&c, "app.U", "x")[..] else {
                let c = w.run_under(&[], allow_holes);
                let c = w.run_under(&roots, allow_holes);
                let c = w.run_under(&roots, allow_holes);
                let rests: Vec<&String> = (row(&c, "Reader", "r").into_iter())
                let said = told(&w.run_under(&roots, under));
                let wanted: &[&str] = if parent == two { &["P.Two.a"] } else { &[] };
                told(&c)
                true => Texts::Project(project),
                unreachable!()
                w.run(&roots);
                w.run(&roots);
                w.run_under(&roots, under);
                w.set(
                w.settle_under(&roots, allow_holes);
                }
                }
                }
                };
            "from T use N\nfrom P.Two use a\n\npub i : N\ni = a\n",
            "Inside",
            "pub data N : Type 0 where\n  zero : N\n  suc : N → N\n",
            "T",
            )
            .enumerate()
            .into_iter()
            .laid_out(layout);
            // (a child that is not declared is no module of the tree: it is not asked for)
            ];
            assert!(made.iter().all(|(_, how)| *how == Made), "{at}: {made:?}");
            for (nth, under) in lower.into_iter().enumerate() {
            for edited in [false, true] {
            for run in 1..=3 {
            if mask % 5 == 0 {
            if plain_first {
            if w.allows_holes(under) && c.module("H").is_some() {
            let at = format!("{layout:?}, the whole project: {whole_project}");
            let c = w.run_under(&roots, under);
            let held = |w: &World, run: &str| {
            let lower: [Under; 4] = [
            let made = held(&w, "from nothing");
            let mut w = World::disk(
            let roots: Vec<&str> = (0..every.len())
            let roots: Vec<&str> = (every.into_iter())
            let Texts::Disk(project, library) = w.texts.clone() else {
            let under: Under = if mask % 7 == 3 { plainly } else { allow_holes };
            let w = world(&format!("limits-{plain_first}"), layout, &texts);
            w.set("P", parent);
            w.settle_under(&roots, allow_holes);
            w.texts = match whole_project {
            }
            }
            }
            }
            }
            }
            };
            };
            };
        (
        (
        ("P", one),
        ("P.One", proved),
        ("P.Two", holed),
        ("Reader", "from T use N\n\npub r : N\nr = P.a\n"),
        ),
        ),
        ..opts.limits
        for (step, parent) in [one, two, one, shut, two, lone, two, shut, one]
        for mask in 1..1usize << every.len() {
        for plain_first in [false, true] {
        for whole_project in [false, true] {
        let mut w = world("mod-lines", layout, &texts);
        let mut w = world("sets", layout, &texts);
        max_steps: N,
        w.run_under(&every, allow_holes);
        {
        }
        }
        }
        }
    ];
    allow_holes(CheckOptions { limits, ..opts })
    allow_holes(more_steps(opts))
    for layout in LAYOUTS {
    for layout in LAYOUTS {
    for layout in LAYOUTS {
    for layout in LAYOUTS {
    let beside = "from base.H use N, good\n\npub w : N\nw = good\n";
    let every = texts.map(|(name, _)| name);
    let every = texts.map(|(name, _)| name);
    let holed = "from T use N\n\npub a : N\na = ?\n";
    let limits = antt_terms::store::Limits {
    let lone = "pub mod One\npub from P.One use *\n";
    let one = "pub mod One\npub mod Two\npub from P.One use *\n";
    let proof = "from H use N, zero, suc\n\nabbrev pub plus : N → N → N\nplus zero m = m\nplus (suc n) m = suc (plus n m)\n\npub four : Id N (plus (suc (suc zero)) (suc (suc zero))) (suc (suc (suc (suc zero))))\nfour = refl\n";
    let proved = "from T use N, zero\n\npub a : N\na = zero\n";
    let rests = "from base.H use N, f\n\npub x : N\nx = f\n";
    let roots = ["H", "U", "W", "Proof"];
    let shut = "pub mod One\nmod Two\npub from P.One use *\n";
    let texts = [
    let texts = [("H", H), ("U", U), ("W", W), ("G", HOLED_ABOVE), ("D", D)];
    let texts = [("H", H), ("U", U), ("W", W), ("Proof", proof)];
    let two = "pub mod One\npub mod Two\npub from P.Two use *\n";
    }
    }
    }
    }
    };
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Other limits, `mod` lines that change, other sets of roots, whole libraries and projects.
/// A HOLE IN A DEPENDENCY, for a check of a whole library and for one of a whole project, over files on disk. For the library's check the modules of the library that it depends on are no roots: the one
/// EDITS TO `mod` LINES under the flag. A parent declares two children and passes on the names of one of them; each child has an `a`, and that of the second is a hole. A reader names `P.a`. As the parent's
/// limits says. The runs under the first limits that follow find their way back: all stands again after two of them at most, and the hole is told throughout.
/// lines change, the reader comes to rest on the hole and ceases to: it is unseated each time, and told as a fresh run tells it. A child that is no longer declared, or is private, and comes back.
/// OTHER SETS OF ROOTS. A row speaks only of what its module reaches, so a line that one set of roots has made is good for another. Every set of the five modules but the empty one, one after another,
/// stands: nothing stands. So under a limit that is one step higher, where all is kept; and under limits so low that something meets them, where the run says what a fresh run under those
/// THE LIMITS stand under every line of the flag's record too, and under the plain lines that a run under the flag goes by. A run under the flag with other limits, over a directory in which all
/// Under `--allow-holes`, and a limit of `N` steps for each task.
/// Under `--allow-holes`, and a step limit that is one step higher.
/// what `antt check DIR` asks for, every module of every library is a root, and all stand. After a comment in the module with the hole, what reaches it holds.
/// with an edit now and then: each run says what a fresh run over those roots says. A module with a hole that is no root is visited, as every module that is no root is, and told.
/// with the hole is visited in every run, loaded, and told; what rests on it in the library itself stands, with its row, which names the hole by its whole name. For the project's check, which is
fn a_mod_line_that_changes_unseats_what_walks_through_it_under_the_flag_too() {
fn a_whole_library_and_a_whole_project_stand_over_a_hole_in_a_dependency() {
fn every_set_of_roots_says_what_a_fresh_run_over_it_says() {
fn holes_and_more_steps(opts: CheckOptions) -> CheckOptions {
fn holes_and_steps<const N: u64>(opts: CheckOptions) -> CheckOptions {
fn under_other_limits_nothing_stands_under_the_flag_either() {
use super::*;
}
}
}
}
}
}
