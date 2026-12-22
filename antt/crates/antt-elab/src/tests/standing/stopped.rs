








                        unreachable!("it was made so")
                    ..Given::new("a plug-in whose child comes and goes", true)
                    assert!(c.modules.iter().all(|m| m.stopped.is_none()), "{line}");
                    assert_eq!(c.accepted(), gives, "{line}");
                    assert_eq!(w.run_under(roots, under).accepted(), gives, "{line}");
                    assert_eq!(w.run_under(roots, under).stood, roots, "{line}");
                    beside: true,
                    let c = w.run_under(roots, under);
                    let Texts::Plugged(_, plugin) = &mut w.texts else {
                    plugin.leaves_out = if gives { &[] } else { &["G.Text.In"] };
                    };
                "pub mod M\npub mod N\npub mod Late\npub mod Face\npub mod Open\n",
                "src/Lib.antt",
                .accepted()
                .checked
                for gives in [false, true, false] {
                let mut w = World::plugged("not-given", &texts, plugin);
                let plugin = Given {
                }
                };
            "by-a-row",
            "no-line",
            "p.Face.It.Shut",
            "p.M.Loose",
            "p.M.Shut",
            "private",
            "{story}"
            "{story}"
            (
            ("antt-project.json", alone),
            ("antt-project.json", r#"{"name":"p"}"#),
            ("G.Text", ""),
            ("G.Text.Beside", ""),
            ("OnV", &*on_v),
            ("Over", &*over),
            ("q/antt-project.json", r#"{"name":"q","src":"."}"#),
            ("q/C.antt", c),
            ("q/Lib.antt", "pub mod C\n"),
            ("src/Face.antt", "pub use p.M as It\n"),
            ("src/Face.antt", "pub use p.Open as It\n"),
            ("src/K.antt", c),
            ("src/Lib.antt", "pub mod N\npub mod Late\npub mod K\n"),
            ("src/M.antt", "pub mod C\nmod Shut\n"),
            ("src/M.antt", "pub mod C\npub mod Loose\n"),
            ("src/M.antt", "pub mod C\npub mod Shut\n"),
            ("src/M/C.antt", c),
            ("src/M/Loose.antt", c),
            ("src/M/Shut.antt", c),
            ("src/N.antt", &format!("{user}\n{c}")),
            ("src/N.antt", &user),
            ("src/N/note", ""),
            ("src/Open.antt", "pub mod Shut\n"),
            ("src/Open/Shut.antt", c),
            (user, &*text),
            ),
            // (a run that keeps no record, and writes no file)
            // (an edit beside them, and one above)
            assert!(!w.run_under(&FOUR, under).accepted());
            assert!(w.run_under(&FOUR, under).accepted(), "{story}");
            assert_eq!(stops_kept(&w, &FOUR, under), ["B", "C"], "{story}");
            assert_eq!(w.run_under(&FOUR, under).sources_parsed, 0, "{story}");
            assert_eq!(w.run_under(&FOUR, under).stood, ["A", "B", "C"], "{story}");
            assert_eq!(w.run_under(&FOUR, under).stood, ["D"], "{story}");
            assert_eq!(w.run_under(&FOUR, under).stood, FOUR, "{story}");
            for under in [plainly as Under, allow_holes] {
            ITS_TEXTS[1],
            let mut w = four(&format!("stop-{story}"));
            stopped,
            stops_kept(&w, &["p.M.C", "p.N"], plainly),
            w.run_under(&["p.M.C", "p.N"], plainly).accepted(),
            w.run_under(&FOUR, session_wanted);
            w.set("B", broken);
            w.set("C", &format!("{C}-- a comment\n"));
            w.set("D", &format!("{D}-- a comment\n"));
            w.set("K.Other", D);
            w.set(mended, by);
            w.settle(&FOUR);
            w.with_the_record(&["p.K", "p.N"], plainly)
            }
        (
        (
        (
        ("below", format!("from K.In use U\n{B}"), ("K.In", D)),
        ("child", format!("mod In\n{B}"), ("B.In", D)),
        ("G.Text.Beside", "use G.Text.In as M", "M.U"),
        ("mod K\n", "src/N/K.antt"),
        ("module", format!("from Gone use U\n{B}"), ("Gone", D)),
        ("name", format!("pub from A use gone\n{B}"), ("A", &more)),
        ("no-dependency", "q.C", ("antt-project.json", over_q)),
        ("no-file", "p.Late", ("src/Late.antt", c)),
        ("parse", format!("{B}\nq : (\n"), ("B", B)),
        ("T", "from G.Text.In use U", "U"),
        ("use p.Late as L\n", "src/Late.antt"),
        ),
        ),
        ),
        );
        );
        .collect()
        .filter(kept)
        .iter()
        .map(|m| m.name.clone())
        // (a module that its parent's `mod` lines do not declare is gone past: the file is refused, not stopped)
        ];
        ];
        ];
        assert!(
        assert!(!again.accepted() && again.stood.contains(&"p.N".to_string()));
        assert!(!w.run_under(&FOUR, under).accepted());
        assert!(!w.run_under(&FOUR, under).accepted());
        assert!(w.run_under(&FOUR, under).accepted());
        assert_eq!(
        assert_eq!([accepted(), accepted()], [false, true], "{user}");
        for (story, broken, (mended, by)) in &stories {
        for _ in 0..2 {
        for roots in [&["Over"][..], &[user, "Over", "OnV"]] {
        let accepted = || {
        let again = w.run_under(&["p.M.C", "p.N"], plainly);
        let laid = [
        let laid = [
        let mut w = four("past-a-name");
        let mut w = World::disk(&format!("stop-{story}"), "antt-project.json", "p", &laid);
        let on_v = format!("from {user} use v\n\npub o : Type 0\no = v\n");
        let over = format!("from {user} use t\n\npub o : Type 1\no = t\n");
        let stopped: &[&str] = if story == "no-line" { &[] } else { &["p.N"] };
        let text = format!("{line}\n\npub t : Type 1\nt = Type 0\n\npub v : Type 0\nv = {name}\n");
        let texts = [
        let user = format!("from {path} use c\n\npub n : Type 1\nn = c\n");
        let w = World::disk("stop-late", "antt-project.json", "p", &laid);
        MEDDLE.set(Some(("p.N", w.at(late), c.as_bytes().to_vec())));
        w.set("A", &format!("{A}\nabbrev gone : N\ngone = z\n"));
        w.set("A", &format!("{A}\nabbrev pub gone : N\ngone = z\n"));
        w.set("A", A);
        w.set("B", &B.replace("N, x", "N, x, gone"));
        w.set(mended, by);
        w.settle(&FOUR);
        }
        }
        }
        };
    ] {
    ] {
    ];
    ];
    assert!(stops_kept(&w, &["C"], plainly).is_empty());
    assert!(stops_kept(&w, &FOUR, plainly).is_empty());
    assert!(stops_kept(&w, &FOUR, plainly).is_empty());
    c.modules
    for (story, path, (mended, by)) in stories {
    for (user, late) in [
    for (user, line, name) in [
    for under in [plainly as Under, allow_holes] {
    for under in [plainly as Under, allow_holes] {
    let (alone, over_q) = (r#"{"name":"p"}"#, r#"{"name":"p","mounts":{"q":"q"}}"#);
    let c = "pub c : Type 1\nc = Type 0\n";
    let c = "pub c : Type 1\nc = Type 0\n";
    let c = w.run_under(roots, under);
    let kept = |m: &&ModuleReport| m.stopped.is_some() && c.stood.contains(&m.name);
    let more = format!("{A}\nabbrev pub gone : N\ngone = z\n");
    let mut w = four("stop-cycle");
    let stories = [
    let stories: [(&str, String, (&str, &str)); 5] = [
    w.run_under(roots, under);
    w.set("A", &format!("from C use p\n{A}"));
    w.set("A", A);
    w.set("B", "pub from A use gone\n");
    w.set("C", "from A use N\n\npub c : N\nc = B.y\n");
    }
    }
    }
    }
    }
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A root that was stopped before its first declaration stands stopped, while nothing that its check went by has moved.
/// A `use` of a child that the host does not give is refused without stopping the file. The refusal goes when the child is given, though no text or mark changed.
/// A name that the check goes past stops nothing, and its refusal goes when the module offers the name.
/// Not kept: a stop on a cycle, whose cause lies beyond the path; and one of a module that is no root. Nor does a module that was not stopped stand over a stop.
/// The line speaks of the files as the check met them, though the missing one comes before the run is over.
/// Two runs of `roots`; of the second, the stopped modules that were not visited.
fn a_file_that_comes_while_the_run_is_on_is_seen_by_the_next() {
fn a_module_that_a_host_does_not_give_is_refused_until_it_is_given() {
fn a_refused_name_of_a_use_line_is_refused_until_its_module_offers_it() {
fn a_stop_at_a_path_through_files_is_kept_until_the_path_leads_somewhere() {
fn a_stop_is_kept_until_its_cause_moves() {
fn stops_kept(w: &World, roots: &[&str], under: Under) -> Vec<String> {
fn what_is_not_kept() {
use super::*;
}
}
}
}
}
}
}
