// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A root that was stopped before its first declaration stands stopped, while nothing that its check went by has moved.

use super::*;

/// Two runs of `roots`; of the second, the stopped modules that were not visited.
fn stops_kept(w: &World, roots: &[&str], under: Under) -> Vec<String> {
    w.run_under(roots, under);
    let c = w.run_under(roots, under);
    let kept = |m: &&ModuleReport| m.stopped.is_some() && c.stood.contains(&m.name);
    c.modules
        .iter()
        .filter(kept)
        .map(|m| m.name.clone())
        .collect()
}

#[test]
fn a_stop_is_kept_until_its_cause_moves() {
    let more = format!("{A}\nabbrev pub gone : N\ngone = z\n");
    let stories: [(&str, String, (&str, &str)); 5] = [
        ("name", format!("pub from A use gone\n{B}"), ("A", &more)),
        ("module", format!("from Gone use U\n{B}"), ("Gone", D)),
        ("below", format!("from K.In use U\n{B}"), ("K.In", D)),
        ("child", format!("mod In\n{B}"), ("B.In", D)),
        ("parse", format!("{B}\nq : (\n"), ("B", B)),
    ];
    for under in [plainly as Under, allow_holes] {
        for (story, broken, (mended, by)) in &stories {
            let mut w = four(&format!("stop-{story}"));
            w.set("K.Other", D);
            w.settle(&FOUR);
            w.set("B", broken);
            assert_eq!(stops_kept(&w, &FOUR, under), ["B", "C"], "{story}");
            assert_eq!(w.run_under(&FOUR, under).sources_parsed, 0, "{story}");
            // (a run that keeps no record, and writes no file)
            w.run_under(&FOUR, session_wanted);
            assert_eq!(w.run_under(&FOUR, under).stood, FOUR, "{story}");
            // (an edit beside them, and one above)
            w.set("D", &format!("{D}-- a comment\n"));
            assert_eq!(w.run_under(&FOUR, under).stood, ["A", "B", "C"], "{story}");
            w.set("C", &format!("{C}-- a comment\n"));
            assert_eq!(w.run_under(&FOUR, under).stood, ["D"], "{story}");
            w.set(mended, by);
            assert!(w.run_under(&FOUR, under).accepted(), "{story}");
        }
    }
}

/// A name that the check goes past stops nothing, and its refusal goes when the module offers the name.
#[test]
fn a_refused_name_of_a_use_line_is_refused_until_its_module_offers_it() {
    for under in [plainly as Under, allow_holes] {
        let mut w = four("past-a-name");
        w.settle(&FOUR);
        w.set("B", &B.replace("N, x", "N, x, gone"));
        for _ in 0..2 {
            assert!(!w.run_under(&FOUR, under).accepted());
        }
        w.set("A", &format!("{A}\nabbrev gone : N\ngone = z\n"));
        assert!(!w.run_under(&FOUR, under).accepted());
        w.set("A", &format!("{A}\nabbrev pub gone : N\ngone = z\n"));
        assert!(w.run_under(&FOUR, under).accepted());
        w.set("A", A);
        assert!(!w.run_under(&FOUR, under).accepted());
    }
}

#[test]
fn a_stop_at_a_path_through_files_is_kept_until_the_path_leads_somewhere() {
    let (alone, over_q) = (r#"{"name":"p"}"#, r#"{"name":"p","mounts":{"q":"q"}}"#);
    let c = "pub c : Type 1\nc = Type 0\n";
    let stories = [
        (
            "private",
            "p.M.Shut",
            ("src/M.antt", "pub mod C\npub mod Shut\n"),
        ),
        (
            "no-line",
            "p.M.Loose",
            ("src/M.antt", "pub mod C\npub mod Loose\n"),
        ),
        ("no-file", "p.Late", ("src/Late.antt", c)),
        ("no-dependency", "q.C", ("antt-project.json", over_q)),
        (
            "by-a-row",
            "p.Face.It.Shut",
            ("src/Face.antt", "pub use p.Open as It\n"),
        ),
    ];
    for (story, path, (mended, by)) in stories {
        let user = format!("from {path} use c\n\npub n : Type 1\nn = c\n");
        let laid = [
            ("antt-project.json", alone),
            ("q/antt-project.json", r#"{"name":"q","src":"."}"#),
            ("q/Lib.antt", "pub mod C\n"),
            ("q/C.antt", c),
            (
                "src/Lib.antt",
                "pub mod M\npub mod N\npub mod Late\npub mod Face\npub mod Open\n",
            ),
            ("src/M.antt", "pub mod C\nmod Shut\n"),
