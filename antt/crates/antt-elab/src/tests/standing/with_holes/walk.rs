










                        0 => at.open_type[k][d] = true,
                        body => at.body[k][d] = body,
                    "the walk over holes that begins at {}, {:?}, stopped at step {}: {}",
                    (at.body[k][d], at.open_type[k][d]) = (0, false);
                    // (a plain hole half of the time; 0: the type)
                    let to = [1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 5, 5, 6, 3, 4, 0][next(16)];
                    match to {
                    self.0,
                    self.1,
                    self.2.get(),
                    self.3.borrow()
                    std::panic::resume_unwind(panic);
                    w.cache(road)
                    w.cache_of_the_flag(road)
                    what = format!("{}.{} gets {to}", every[k], WALKED[k].2[d].0);
                    what = format!("{}.{} is mended", every[k], WALKED[k].2[d].0);
                    }
                "; the checked file of {name} goes (of the flag's directory: {of_the_flag})"
                "{what}; record gone: {gone}; under the flag: {}; run {run}; roots {roots:?}",
                (at.body[*k][*d], at.open_type[*k][*d]) = (0, false);
                );
                .collect();
                .map(|&(start, layout)| scope.spawn(move || walk_over_holes(start, 200, layout)))
                at.comment[k] += 1;
                at.open_data = !at.open_data;
                at.parent = next(PARENTS.len());
                eprintln!(
                if amiss && next(10) < 7 {
                if let Err(panic) = walk.join() {
                let (k, d) = declared[next(declared.len())];
                let _ = std::fs::remove_file(cache.path_of(name));
                let amiss = at.body[k][d] != 0 || at.open_type[k][d];
                let cache = if of_the_flag {
                let k = next(WALKED.len());
                let standing = c.modules.iter().filter(|m| stands(how(m)));
                met[0] += usize::from(standing.clone().any(rests_on_a_hole));
                met[1] += usize::from((1..c.modules.len()).contains(&standing.count()));
                met[2] += usize::from(c.modules.iter().any(rests_on_a_hole));
                w.allows_holes(under)
                what = "the data type".into();
                what = format!("a comment in {}", every[k]);
                what = format!("the parent's lines {}", at.parent);
                }
                }
                } else {
                } else {
                };
            "{layout:?}: runs under the flag in which a module stood over a hole, in which some stood and some did not, in which a hole was told: {met:?}"
            ("c1", "N", "a1"),
            ("c2", "N", "suc zero"),
            ("c3", "Id N a1 zero", "refl"),
            ("g1", "N", "a2"),
            ("g2", "N", "f1"),
            ("g3", "Id N a2 (suc (suc zero))", "refl"),
            ("g4", "T", "t zero"),
            ("h1", "N", "d1"),
            ("h2", "N", "g1"),
            ("h3", "N", "i2"),
            ("h4", "N", "pick d1 i2"),
            (false, false) => plainly,
            (false, true) => session_wanted,
            (name.strip_prefix("instance ")).map_or(("", name), |name| ("instance ", name));
            (true, false) => allow_holes,
            (true, true) => wanted_with_holes,
            );
            );
            *place.3.borrow_mut() = format!(
            .collect(),
            .collect(),
            .collect();
            .filter(|k| step % 3 != 2 || mask & (1 << k) != 0)
            .iter()
            .iter()
            .map(|(.., decls)| vec![0; decls.len()])
            .map(|(.., decls)| vec![false; decls.len()])
            .map(|k| (k + from) % every.len())
            .map(|k| every[k])
            .wrapping_add(1442695040888963407);
            .wrapping_mul(6364136223846793005)
            0 => body,
            0..=44 => {
            45..=54 => {
            55..=59 => {
            60..=65 => {
            _ => {}
            at.open_data = false;
            for (k, d) in &declared {
            for road in [WITH, WITHOUT] {
            for walk in walks {
            if std::thread::panicking() {
            if w.allows_holes(under) {
            let (name, of_the_flag) = (every[next(every.len())], next(2) == 0);
            let _ = std::fs::remove_file(w.record());
            let _ = std::fs::remove_file(w.record_of_the_flag());
            let argument = if at.open_data { "?" } else { "N" };
            let c = w.run_under(&roots, under);
            let walks: Vec<_> = (some.iter())
            met.iter().all(|&runs| runs >= 8),
            next(1 << every.len()) | 1 << next(every.len()),
            next(every.len()),
            other => BODIES[other - 1],
            text += &format!("\npub data T : Type 0 where\n  t : {argument} → T\n");
            w.set(name, &walked_text(&at, k));
            what += &format!(
            what = "all is mended".into();
            }
            }
            }
            }
            }
            }
            }
            }
            }
        "from l.Aa use a1, a2\nfrom l.Ba use N, zero, suc\n",
        "from l.Ba use N, zero, suc, b1, b2\n",
        "from l.Ba use N, zero, suc, b2\nfrom l.Ca use c1\n",
        "from l.Ba use N, zero, suc\n",
        "from l.Ba use N, zero, suc\n",
        "from l.Ba use N, zero, suc\n",
        "from l.Ba use N, zero, suc\n",
        "from l.Ba use N, zero, suc\n\naxiom pub ax : N\n",
        "from l.Ba use N, zero, suc\n\npub record Cl : Type 0 where\n  pub v : N\n\nabbrev pub get : ⦃c : Cl⦄ → N\nget ⦃c⦄ = c.v\n",
        "from l.Ba use N, zero\nfrom l.La use get, la\n",
        "from l.Da use d1, d2\nfrom l.Ga use g1\nfrom l.Ba use N, zero, suc, pick\nfrom l.Ia use i2\n",
        "from l.Fa use a2, f1\nfrom l.Ba use N, zero, suc\nfrom l.Ea use T, t\n",
        "l.Aa",
        "l.Ba",
        "l.Ca",
        "l.Da",
        "l.Ea" => {
        "l.Ea",
        "l.Fa",
        "l.Ga",
        "l.Ha",
        "l.Ia",
        "l.Ka",
        "l.La",
        "l.Ma",
        "l.Pa" => text += PARENTS[at.parent],
        "l.Pa.One",
        "l.Pa.Two",
        "pub data N : Type 0 where\n  zero : N\n  suc : N → N\n\nabbrev pub pick : N → N → N\npick a b = a\n",
        "pub from l.Aa use a1, a2\nfrom l.Ba use N, zero, suc\n",
        &[
        &[
        &[
        &[("a", "N", "suc zero")],
        &[("a", "N", "zero")],
        &[("a1", "N", "b1"), ("a2", "N", "suc b2")],
        &[("b1", "N", "zero"), ("b2", "N", "suc b1")],
        &[("d1", "N", "c1"), ("d2", "N", "b2")],
        &[("e1", "N", "l.Aa.a2"), ("e2", "N", "zero")],
        &[("f1", "N", "a1"), ("f2", "N", "suc zero")],
        &[("i1", "N", "zero"), ("i2", "N", "ax")],
        &[("instance la", "Cl", "record { v = zero }")],
        &[("k1", "N", "l.Pa.a")],
        &[("m1", "N", "get"), ("m2", "Id N m1 zero", "refl")],
        (state >> 33) as usize % below
        );
        );
        .collect();
        .collect();
        .flat_map(|(k, (.., decls))| (0..decls.len()).map(move |d| (k, d)))
        .flat_map(|start| LAYOUTS.map(|layout| (start, layout)))
        // (three times in four it is run again, with nothing edited)
        // now and then a record goes, or both; or a checked file, on both roads
        // two steps in three are over all the modules; the third over those that a mask picks, from some place on, round
        ],
        ],
        ],
        _ => {}
        assert!(
        body: WALKED
        comment: vec![0; WALKED.len()],
        fn drop(&mut self) {
        for (k, name) in every.iter().enumerate() {
        for run in 0..1 + usize::from(next(4) != 0) {
        if gone == 0 || gone == 2 {
        if gone == 1 || gone == 2 {
        if next(10) == 0 {
        if next(15) == 0 {
        Layout,
        let (mark, name) =
        let (mask, from) = (
        let body = match at.body[k][d] {
        let gone = next(12);
        let met = walk_over_holes(818, 70, layout);
        let mut what = String::from("no edit");
        let roots: Vec<&str> = (0..every.len())
        let ty = if at.open_type[k][d] { "?" } else { ty };
        let under: Under = match (next(10) < 7, next(12) == 0) {
        match next(100) {
        open_data: false,
        open_type: WALKED
        parent: 0,
        place.2.set(step);
        session_wanted(allow_holes(opts))
        state = state
        std::cell::Cell<usize>,
        std::cell::RefCell<String>,
        std::thread::scope(|scope| {
        text += &format!("-- edit {}\n", at.comment[k]);
        text += &format!("{mark}abbrev pub {name} : {ty}\n{name} = {body}\n\n");
        u64,
        }
        }
        }
        }
        }
        }
        }
        }
        }
        });
        };
        };
    "pub mod One\nmod Two\npub from l.Pa.One use *\n",
    "pub mod One\npub mod Two\npub from l.Pa.One use *\n",
    "pub mod One\npub mod Two\npub from l.Pa.Two use *\n",
    &'static [(&'static str, &'static str, &'static str)],
    &'static str,
    &'static str,
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    ("l.Pa", "", &[]),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    );
    // (`instance la` declares an instance named `la`: [`walked_text`]. It is dug and filled like any definition, and `m1` finds it by instance search.)
    // (a generator of the plainest kind: the same walk in every run of the test)
    // (eight at a time)
    // (its data type is written by the walk: [`walked_text`])
    // (its lines are written by the walk)
    /// by module and declaration: 0, its own body; else one of [`BODIES`], counted from 1
    /// by module and declaration: its type is a hole
    /// by module: how often its comment has changed
    /// Says where a walk was when a comparison failed.
    /// the argument of the data type's constructor is a hole
    /// which of [`PARENTS`]
    body: Vec<Vec<usize>>,
    comment: Vec<usize>,
    fn wanted_with_holes(opts: CheckOptions) -> CheckOptions {
    for (d, &(name, ty, body)) in decls.iter().enumerate() {
    for layout in LAYOUTS {
    for some in starts.chunks(8) {
    for step in 0..steps {
    if at.comment[k] > 0 {
    impl Drop for At {
    let (name, head, decls) = WALKED[k];
    let declared: Vec<(usize, usize)> = (WALKED.iter().enumerate())
    let every = WALKED.map(|(name, ..)| name);
    let laid: Vec<(&str, &str)> = every.iter().zip(&laid).map(|(n, t)| (*n, &t[..])).collect();
    let laid: Vec<String> = (0..WALKED.len()).map(|k| walked_text(&at, k)).collect();
    let mut at = Walked {
    let mut met = [0; 3];
    let mut next = |below: usize| {
    let mut state = start;
    let mut text = head.to_string();
    let mut w = world(&format!("walk-{start}"), layout, &laid);
    let place = At(start, layout, Default::default(), Default::default());
    let starts: Vec<(u64, Layout)> = (1..=16)
    match name {
    met
    open_data: bool,
    open_type: Vec<Vec<bool>>,
    parent: usize,
    struct At(
    text
    text += "\n";
    }
    }
    }
    }
    }
    }
    }
    }
    };
    };
#[ignore = "it takes minutes of processor time: run it after a change to crates/antt-elab/src/session/standing.rs, crates/antt-elab/src/judged.rs or crates/antt-elab/src/incr/reuse.rs"]
#[test]
#[test]
);
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Random walks that dig and fill holes.
/// [`World::run_under`] holds every run to the road without the records and to a fresh run, row by row, goals and all. The test itself sees to it that the walk has runs under the flag in which a module
/// A module of the walk: its name, the lines that stand before its declarations, and its declarations, each with its name, its type and its body.
/// A WALK OF EDITS AND RUNS, made by a fixed rule. Each step digs a hole (in a body, with a name, as a probe, in a type, in a data type), fills one, fills all,
/// bodies, a path alone, a `pub use`, a data type, an axiom and what rests on it, a declaration that rests on two others, and a parent that passes on the names of one of its children.
/// breaks a body, gives it another value, changes a comment or the parent's `mod` lines, or does nothing. Then it checks all the modules or some of them, in some order, under the flag or
/// not, and of those in which a hole was told.
/// that states a hole or rests on one stands, runs in which some roots stand and some are visited, and runs in which a hole is told.
/// The bodies that a declaration of the walk can have in place of its own: a hole, a hole with a name, a probe, a body that is refused, and two other values.
/// The lines that the parent of the walk can have.
/// The modules of the walk: each with the lines that stand before its declarations, and its declarations, each with its type and its body as they are when all is well. There are proofs that read
/// The same walk from sixteen other starts, each of two hundred steps, in both layouts.
/// The text of the `k`th module of the walk.
/// The walk of `steps` steps that begins at `start`. It gives the number of runs under the flag in which a module that states a hole or rests on one stood, of those in which some modules stood and some did
/// Where a walk stands.
/// without it, now and then for a caller that wants the session; mostly twice, with nothing edited between. Now and then one of the records is taken away, or both, or a checked file.
];
];
const BODIES: [&str; 6] = ["?", "?h", "{! zero !}", "N", "suc zero", "suc (suc zero)"];
const PARENTS: [&str; 3] = [
const WALKED: [WalkedModule; 15] = [
fn a_walk_that_digs_and_fills_holes_says_what_a_fresh_run_says() {
fn longer_walks_that_dig_and_fill_holes_say_what_a_fresh_run_says() {
fn walk_over_holes(start: u64, steps: usize, layout: Layout) -> [usize; 3] {
fn walked_text(at: &Walked, k: usize) -> String {
struct Walked {
type WalkedModule = (
use super::*;
}
}
}
}
}
