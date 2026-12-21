// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A checked file IN PART (docs/packaging.md §4.3a): the file of a module that was not admitted whole. It holds what was admitted, and states what was not: on its
//! `skipped` line the reports of the declarations that were plainly skipped, for resting on a name that was not admitted; on its `refused` line the names of all the others.
//!
//! What is held here:
//! - what READS such a module has an ordinary checked file, is judged by its reads, and stands as judged;
//! - a module in which nothing but skips is amiss is TAKEN from its file, on every road, with a row for each skip, in the words of the run that elaborated it;
//! - a module with a refusal of its own is made from its text, unless the record keeps its refusals;
//! - a mend below unseats each skip that rests on it;
//! - no report of such a module ever reads as an admitted module's. A host goes by the rows, so a report that has lost them is a wrong yes.
//!
//! Every [`World::run`] holds a run with the record of what was judged to one without it and to one over an empty directory: the verdicts, every row that is not simply admitted with its
//! words, places and steps, and what lies in the directories. So most tests here need to state only how each module came.

use super::*;

// ------------------------------------------------------------------------------------------------ the texts

/// It has a refusal of its own, `bad`, and a declaration that is skipped for resting on that.
const FAILS: &str = "abbrev pub good : Type 1\ngood = Type 0\n\nabbrev pub bad : Type 0\nbad = Type 0\n\nabbrev pub worse : Type 1\nworse = bad\n";
/// [`FAILS`], mended.
const MENDED: &str = "abbrev pub good : Type 1\ngood = Type 0\n\nabbrev pub bad : Type 1\nbad = Type 0\n\nabbrev pub worse : Type 1\nworse = bad\n";
/// It uses what is admitted of `A`, and nothing else.
const USES_GOOD: &str = "from A use good\n\nabbrev pub q : Type 1\nq = good\n";
/// One declaration of it is admitted, and one is skipped.
const USES_BAD: &str = "from A use good, bad\n\nabbrev pub fine : Type 1\nfine = good\n\nabbrev pub waits : Type 1\nwaits = bad\n";
/// Two skips, the second of which rests on the first, a row of its own module.
const USES_BAD_TWICE: &str = "from A use good, bad\n\nabbrev pub x : Type 1\nx = good\n\nabbrev pub y : Type 1\ny = bad\n\nabbrev pub z : Type 1\nz = y\n";
/// It is admitted whole, over a module that is not.
const USES_FINE: &str = "from S use fine\n\nabbrev pub k : Type 1\nk = fine\n";
/// A link further in the chain: it rests on a name that was itself skipped.
const USES_WAITS: &str = "from S use waits\n\nabbrev pub further : Type 1\nfurther = waits\n";
/// It imports `A`, and uses nothing of it. Its `use` line names the failing proof, which is a read of that row.
const ONLY_IMPORTS: &str = "from A use bad\n\nabbrev pub i : Type 1\ni = Type 0\n";

/// The author's loop: one module with a failing proof, and what stands above it and beside it.
const LOOP: [(&str, &str); 8] = [
    ("A", FAILS),
    ("Q", USES_GOOD),
    ("S", USES_BAD),
    ("S1", USES_BAD_TWICE),
    ("K", USES_FINE),
    ("K2", USES_WAITS),
    ("I", ONLY_IMPORTS),
    ("D", D),
];

fn names<const N: usize>(texts: &[(&'static str, &str); N]) -> [&'static str; N] {
    texts.map(|(name, _)| name)
}

fn commented(text: &str) -> String {
    format!("{text}-- a comment\n")
}

/// What a run told, by name: the order of the reports is [`World::run`]'s to hold.
fn by_name(told: &Told) -> BTreeMap<&str, How> {
    told.iter()
        .map(|(name, how)| (name.as_str(), *how))
        .collect()
}

/// [`by_name`] of a list that is written out.
fn so<'a>(list: &[(&'a str, How)]) -> BTreeMap<&'a str, How> {
    list.iter().copied().collect()
}

/// The head of what lies at the place of the module `name` in the directory that keeps its record.
fn head(w: &World, name: &str) -> crate::artifact::Header {
    let bytes = std::fs::read(w.cache(WITH).path_of(name)).expect("a file lies there");
    crate::artifact::Header::parse(&bytes).expect("it has a head")
}

/// What lies at the place of each of `names` in that directory.
fn places(w: &World, names: &[&str]) -> Vec<Option<Vec<u8>>> {
    (names.iter())
        .map(|name| std::fs::read(w.cache(WITH).path_of(name)).ok())
        .collect()
}

/// Those of `names` at whose places other bytes lie `now` than lay there `before` ([`places`]).
fn moved<'n>(
    before: &[Option<Vec<u8>>],
    now: &[Option<Vec<u8>>],
    names: &[&'n str],
) -> Vec<&'n str> {
    let differ = before
        .iter()
        .zip(now)
        .zip(names)
        .filter(|((a, b), _)| a != b);
    differ.map(|(_, name)| *name).collect()
}

/// The names that the skipped line of a head lists.
fn skipped(head: &crate::artifact::Header) -> Vec<String> {
    let rows = head.skipped.iter().flat_map(|line| line.0.as_array());
    (rows.flatten())
        .map(|row| row["name"].as_str().expect("a name").to_string())
        .collect()
}

// ------------------------------------------------------------------------------------------------ axioms below, in and above a refusal

/// A FILE IN PART STATES WHAT THE ITEMS THAT IT HOLDS REST ON, and nothing of what was not admitted. `Ax` has two axioms. `A` has an axiom of its own, an abstract
/// definition over one of `Ax`'s, and `bad`, which mentions the other and is refused or mended. Above it: a reader of the good half, a module with a skip and an axiom of its own, a reader of
/// that one's good half, and a skip over a skip. After each edit three runs over all the modules, and one over each of two roots alone: what each module rests on, and the run's own list, are
/// what a run from nothing gives. So an axiom that only the text of a refused declaration mentions is on no list above it; it comes onto the lists above with the mend, and goes with the next refusal; and an
/// abstract body that takes up another axiom beside a refusal moves the lists of all that rests on it.
#[test]
fn a_file_in_part_states_the_axioms_that_what_it_holds_rests_on() {
    let a = |good: &str, bad: &str| {
        format!(
            "from Ax use low, other\n\naxiom pub own : Type 1\n\npub good : Type 1\ngood = {good}\n\npub by-own : Type 1\nby-own = own\n\npub bad : Type 1\nbad = {bad}\n\npub worse : Type 1\nworse = bad\n"
        )
    };
    let above = [
        ("Q", "from A use good\n\npub q : Type 1\nq = good\n"),
        (
            "S",
            "from A use good, bad\n\naxiom pub top : Type 1\n\npub fine : Type 1\nfine = good\n\npub by-top : Type 1\nby-top = top\n\npub waits : Type 1\nwaits = bad\n",
        ),
        ("K", "from S use fine\n\npub k : Type 1\nk = fine\n"),
        ("W", "from S use waits\n\npub w : Type 1\nw = waits\n"),
    ];
    let world = |test: &str, a: &str| {
        let low = [
            ("Ax", "axiom pub low : Type 1\n\naxiom pub other : Type 1\n"),
            ("A", a),
        ];
        let texts: Vec<(&str, &str)> = low.into_iter().chain(above).collect();
        World::memory(test, &texts)
    };
    let lists = |c: &LibraryChecked| -> (BTreeMap<String, Vec<String>>, Vec<String>) {
        let whole = |on: &[crate::session::RestedOn]| on.iter().map(|a| a.whole_name()).collect();
        (
            (c.modules.iter())
                .map(|m| (m.name.clone(), whole(&m.rests_on)))
                .collect(),
            whole(&c.axioms_rested_on()),
        )
    };
    const REFUSED: &str = "other other";
    // (refused too, over a `where` function that rests on the axiom; and that one mended)
    const REFUSED_OVER_A_HELPER: &str = "h h\n  where\n    h : Type 1\n    h = other";
    const BY_A_HELPER: &str = "h\n  where\n    h : Type 1\n    h = other";
    let all = ["Ax", "A", "Q", "S", "K", "W"];
    // (the text of `A`; what `K` rests on; what `W` rests on)
    let steps: [(String, &[&str], &[&str]); 10] = [
        (a("low", REFUSED), &["Ax.low"], &[]),
        (commented(&a("low", REFUSED)), &["Ax.low"], &[]),
        (a("other", REFUSED), &["Ax.other"], &[]),
        (a("low", "other"), &["Ax.low"], &["Ax.other"]),
        (a("low", REFUSED), &["Ax.low"], &[]),
        (a("Type 0", REFUSED), &[], &[]),
        (a("Type 0", "own"), &[], &["A.own"]),
        (a("low", REFUSED_OVER_A_HELPER), &["Ax.low"], &[]),
        (a("low", BY_A_HELPER), &["Ax.low"], &["Ax.other"]),
        (a("low", REFUSED_OVER_A_HELPER), &["Ax.low"], &[]),
    ];
    let mut w = world("axioms", &steps[0].0);
    for (n, (text, of_k, of_w)) in steps.iter().enumerate() {
        w.set("A", text);
        let cold = |roots: &[&str]| {
            let test = format!("axioms-cold-{n}-{}", roots.concat());
            lists(&world(&test, text).run_under(roots, plainly))
        };
        let from_nothing = cold(&all);
        assert_eq!(from_nothing.0["K"], *of_k, "PREMISE, step {n}");
        assert_eq!(from_nothing.0["W"], *of_w, "PREMISE, step {n}");
        for run in 1..=3 {
            let c = w.run_under(&all, plainly);
            assert_eq!(lists(&c), from_nothing, "step {n}, run {run}");
            if run == 3 && of_w.is_empty() {
                let how = told(&c);
                assert_eq!(
                    (of(&how, "A"), of(&how, "S"), of(&how, "K")),
                    (Refused, StandsInPart, Stands),
                    "step {n}: {how:?}"
                );
                let stated: Vec<String> = (head(&w, "A").rests_on.iter().flatten())
                    .map(|a| a.whole_name())
                    .collect();
                assert_eq!(stated, from_nothing.0["A"], "step {n}: A's file in part");
            }
        }
        for root in ["K", "W"] {
            let c = w.run_under(&[root], plainly);
            assert_eq!(lists(&c), cold(&[root]), "step {n}, {root} alone");
        }
    }
}

/// WHICH AXIOMS A CHECK ACCEPTS IS ASKED OF A MODULE IN PART IN EVERY RUN. `S` has a skip, an axiom of its own and a definition over an axiom below. It stands in
/// part whatever the run accepts. What it lacks goes by that run alone; and it only waits where it lacks nothing.
#[test]
fn the_axioms_that_a_module_in_part_lacks_go_by_the_run() {
    fn accepting(names: &[&str], opts: CheckOptions) -> CheckOptions {
        let names = names.iter().map(|name| name.to_string()).collect();
        CheckOptions {
            axioms: crate::session::AcceptedAxioms::Only(names),
            ..opts
        }
    }
    let both: Under = |opts| accepting(&["Ax.low", "S.top"], opts);
    let low: Under = |opts| accepting(&["Ax.low"], opts);
    let w = World::memory(
        "accepted",
        &[
            ("Ax", "axiom pub low : Type 1\n"),
            ("A", FAILS),
            (
                "S",
                "from A use bad\nfrom Ax use low\n\naxiom pub top : Type 1\n\npub fine : Type 1\nfine = low\n\npub waits : Type 1\nwaits = bad\n",
            ),
        ],
    );
    let roots = ["Ax", "A", "S"];
    w.run(&roots);
    let runs: [(Under, &[&str]); 4] = [
        (both, &[]),
        (low, &["S.top"]),
        (plainly, &["Ax.low", "S.top"]),
        (both, &[]),
    ];
    for (under, lacks) in runs {
        let c = w.run_under(&roots, under);
        assert_eq!(of(&told(&c), "S"), StandsInPart);
        let s = c.module("S").expect("reported");
        let mut lacked: Vec<String> = s.not_accepted.iter().map(|a| a.whole_name()).collect();
        lacked.sort();
        assert_eq!(lacked, lacks);
        assert_eq!(s.only_waiting(), lacks.is_empty());
        assert_eq!(s.verdict(), Verdict::RejectedUser);
    }
}

/// A line that says nothing but what was SKIPPED has places in it, so the module's text is read for it.
#[test]
fn a_line_that_says_nothing_but_its_skips_is_read_against_the_text() {
    let w = World::memory("skips-alone", &[("A", FAILS), ("S", USES_BAD)]);
    w.run(&["A", "S"]);
    let c = w.run_under(&["A", "S"], plainly);
    assert_eq!(of(&told(&c), "S"), StandsInPart);
    let s = c.module("S").expect("reported");
    assert!(
        (s.decls.iter()).any(|d| d.name == "waits" && d.status != Status::Admitted),
        "{:?}",
        s.decls
    );
}

// ------------------------------------------------------------------------------------------------ the author's loop

/// THE AUTHOR'S LOOP, step by step. One proof fails. From nothing, all is made. Then, with nothing edited, all stands: the module with the failing proof, its refusals kept, and the modules
/// that wait for it too, refused as they were judged. A comment in the failing module: all that reaches it is visited, and kept. The mend: each module with a skip that rests on it is made
/// again, and admitted, and so is the module whose `use` line names the proof; what read only the rest is kept. Broken again: the same modules are made again, and skipped.
#[test]
fn with_one_proof_failing_only_what_an_edit_moves_is_made_again() {
    let mut w = World::memory("loop", &LOOP);
    let roots = names(&LOOP);
    let failing_from_source = so(&[
        ("A", Refused),
        ("S", Refused),
        ("S1", Refused),
        ("K2", Refused),
    ]);
    let cold = w.run(&roots);
    let mut wanted = failing_from_source.clone();
    wanted.extend(so(&[("Q", Made), ("K", Made), ("I", Made), ("D", Made)]));
    assert_eq!(by_name(&cold), wanted);
    let at_rest = so(&[
        ("A", Refused),
        ("Q", Stands),
        ("S", StandsInPart),
        ("S1", StandsInPart),
        ("K", Stands),
        ("K2", StandsInPart),
        ("I", Stands),
        ("D", Stands),
    ]);
    for run in 2..=4 {
        let c = w.run_under(&roots, plainly);
        assert_eq!(by_name(&told(&c)), at_rest, "run {run}");
        let a = c.module("A").expect("reported");
        assert!(refusals_kept(a) && !a.file_written, "run {run}");
    }
    // what lies there
    assert_eq!(head(&w, "A").refused, ["bad"]);
    assert_eq!(skipped(&head(&w, "A")), ["worse"]);
    for (name, waits) in [
        ("S", &["waits"][..]),
        ("S1", &["y", "z"]),
        ("K2", &["further"]),
    ] {
        let head = head(&w, name);
        assert!(head.refused.is_empty() && !head.source_only, "{name}");
        assert_eq!(skipped(&head), waits, "{name}");
    }
    for name in ["Q", "K", "I", "D"] {
        assert!(
            !head(&w, name).in_part() && !head(&w, name).source_only,
            "{name}"
        );
    }
    // a comment in the failing module
    w.set("A", &commented(FAILS));
    let visited = so(&[
        ("A", Refused),
        ("Q", Stands),
        ("S", StandsInPart),
        ("S1", StandsInPart),
        ("K", Stands),
        ("K2", StandsInPart),
        ("I", Stands),
        ("D", Stands),
    ]);
    assert_eq!(by_name(&w.run(&roots)), visited);
    assert_eq!(by_name(&w.run(&roots)), at_rest);
    // the mend
    w.set("A", MENDED);
    let mended = so(&[
        ("A", Made),
        ("Q", Stands),
        ("S", Made),
        ("S1", Made),
        ("K", Stands),
        ("K2", Made),
        ("I", Made),
        ("D", Stands),
    ]);
    let c = w.run_under(&roots, plainly);
    assert_eq!(by_name(&told(&c)), mended);
    assert!(c.accepted());
    assert_eq!(w.run(&roots), all(&roots, Stands));
    for name in roots {
        assert!(!head(&w, name).in_part(), "{name}");
    }
    // broken again
    w.set("A", FAILS);
    let mut broken = failing_from_source;
    broken.extend(so(&[
        ("Q", Stands),
        ("K", Stands),
        ("I", Made),
        ("D", Stands),
    ]));
    assert_eq!(by_name(&w.run(&roots)), broken);
    assert_eq!(by_name(&w.run(&roots)), at_rest);
}

/// A REFUSAL IS KEPT while neither its module nor anything that it reaches changes. `A` rests on `L`, and `Q` on `A`. At rest `A` stands. After an edit above it, it is
/// taken from its file. An edit beneath it has it made again: one that moves nothing, one that moves its words, one that mends it. [`World::run_under`] holds the rows to a fresh run's.
#[test]
fn a_refusal_is_kept_while_nothing_that_it_reaches_changes() {
    let low = |level: u32, name: &str| {
        format!(
            "abbrev pub {name} : Type {level}\n{name} = Type 0\n\nabbrev pub t : Type {level}\nt = {name}\n"
        )
    };
    let a = "from L use t\n\nabbrev pub good : Type 1\ngood = Type 0\n\nabbrev pub bad : t\nbad = Type 0\n\nabbrev pub gap : Type 1\ngap = ?\n";
    let texts = [("L", &low(1, "u")[..]), ("A", a), ("Q", USES_GOOD)];
    let mut w = World::memory("kept", &texts);
    let roots = names(&texts);
    let came = |w: &World| {
        let c = w.run_under(&roots, plainly);
        let a = c.module("A").expect("reported");
        assert!(!c.accepted() && a.decls.iter().any(|d| !d.goals.is_empty()));
        match &a.checked_file {
            CheckedFile::Held(Validity::StandsAsJudged) if refusals_kept(a) => "stands",
            CheckedFile::Held(_) if refusals_kept(a) => "taken",
            _ => "made",
        }
    };
    assert_eq!([came(&w), came(&w)], ["made", "stands"]);
    w.set("Q", &commented(USES_GOOD));
    assert_eq!([came(&w), came(&w)], ["taken", "stands"]);
    let mends = "pub data u : Type 1 where\n\nabbrev pub t : Type 2\nt = Type 1\n";
    for beneath in [&commented(&low(1, "u")), &low(1, "v"), mends] {
        w.set("L", beneath);
        assert_eq!([came(&w), came(&w)], ["made", "stands"], "{beneath}");
    }
    // A run that keeps no record writes the checked file of another state. With the edit undone a check from above does not take that file.
    w.set("L", &low(1, "u"));
    w.run_under(&roots, session_wanted);
    w.set("L", mends);
    w.set("Q", USES_GOOD);
    assert_eq!([came(&w), came(&w)], ["made", "stands"]);
    // not for a run under other limits, nor for one that allows holes
    for under in [more_steps, allow_holes] {
        let c = w.run_under(&roots, under);
        assert!(!refusals_kept(c.module("A").expect("reported")));
    }
    // Under the flag they are kept too, beside the hole's row.
    w.set("L", &low(1, "u"));
    for (kept, above) in [(false, 1), (true, 1), (true, 2)] {
        w.set("Q", &format!("{USES_GOOD}-- {above}\n"));
        let c = w.run_under(&roots, allow_holes);
        let a = c.module("A").expect("reported");
        assert_eq!(refusals_kept(a), kept);
        assert!(a.decls.iter().any(|d| d.stands_in_with_holes()));
    }
    w.set("L", mends);
    w.set("A", &a.replace('?', "Type 0"));
    assert!(w.run_under(&roots, plainly).accepted());
}

/// The same where the run is asked for one module alone, which is admitted whole and stands: what it reaches that is not admitted is reported all the same, with its rows, and the run is
/// not accepted. To some hosts no report means good.
#[test]
fn a_root_that_stands_above_a_refusal_does_not_hide_it() {
    let w = World::memory("one-root", &LOOP);
    for roots in [&["K"][..], &["K2"], &["Q", "K"]] {
        for run in 1..=3 {
            let c = w.run_under(roots, plainly);
            assert!(!c.accepted(), "{roots:?}, run {run}");
            let a = c.module("A").expect("it is reported");
            assert_eq!(how(a), Refused, "{roots:?}, run {run}");
            let row = |name: &str| a.decls.iter().find(|d| d.name == name).expect("its row");
            assert_eq!(
                (row("bad").status, row("worse").status),
                (Status::Rejected, Status::Skipped),
                "{roots:?}, run {run}"
            );
            let s = c.module("S").expect("it is reported");
            assert!(!s.verdict().builds(), "{roots:?}, run {run}");
        }
    }
}

/// A RUN THAT KEEPS NO RECORD leaves the failing module's line, which what stands above needs. So an author who checks one file, or whose editor asks for a session, and who then checks the folder, finds all above the refusal standing as before.
#[test]
fn a_run_that_keeps_no_record_does_not_unseat_what_stands_above_a_refusal() {
    let w = World::memory("no-record-between", &LOOP);
    let roots = names(&LOOP);
    w.run(&roots);
    let said = w.run(&roots);
    let at_rest = by_name(&said);
    assert_eq!(at_rest["K"], Stands, "PREMISE");
    assert_eq!(at_rest["K2"], StandsInPart, "PREMISE");
    // for a caller that wants the session, over all the roots and over some
    for between in [&roots[..], &["K2"], &["A"]] {
        w.run_under(between, session_wanted);
        assert_eq!(
            by_name(&w.run(&roots)),
            at_rest,
            "after a session for {between:?}"
        );
    }
    // the check of one file, which makes what the file imports
    for line in [
        "from K2 use further\n",
        "from A use good\n",
        "from K use k\nfrom Q use q\n",
    ] {
        for which in [WITH, WITHOUT] {
            let (Texts::Memory(texts), cache) = (w.texts.clone(), w.cache(which)) else {
                unreachable!()
            };
            antt_terms::with_large_stack(move |stack| {
                let opts = CheckOptions {
                    cache: Some(cache),
                    ..CheckOptions::on(stack)
                };
                let mut resolve = MemoryModules(texts.into_iter().collect());
                crate::session::check_with(line, "File", &mut resolve, opts)
            });
        }
        assert_eq!(
            by_name(&w.run(&roots)),
            at_rest,
            "after the check of a file: {line}"
        );
    }
}

// ------------------------------------------------------------------------------------------------ every kind of row that stands for nothing

/// The kinds of declaration that can be refused, each in a module of its own with a reader above it: a data type, a record, a
/// member of a `mutual` block, a function one of whose clauses has a `where` that was admitted before another clause was skipped, and a module that passes a refused row on by `pub use`.
const KINDS: [(&str, &str); 20] = [
    ("A", FAILS),
    // (declarations of each kind that are themselves SKIPPED: at the signature, a data type at a constructor's type, a record at a field's type; each with a reader)
    ("SG", "from A use bad\n\nabbrev pub g : bad\ng = Type 0\n"),
    ("USG", "from SG use g\n\nabbrev pub ug : Type 1\nug = g\n"),
    (
        "SD",
        "from A use bad\n\npub data DD : Type 1 where\n  c0 : DD\n  c : bad → DD\n",
    ),
    (
        "USD",
        "from SD use DD, c0\n\nabbrev pub ud0 : DD\nud0 = c0\n",
    ),
    (
        "SR",
        "from A use bad\n\npub record RR : Type 1 where\n  pub f : bad\n",
    ),
    (
        "USR",
        "from SR use RR\n\nabbrev pub ur0 : RR → Type 1\nur0 r = r.f\n",
    ),
    ("BD", "pub data BadD : Type 0 where\n  c1 : Type 5 → BadD\n"),
    (
        "UD",
        "from BD use BadD, c1\n\nabbrev pub ud : Type 1\nud = BadD\n",
    ),
    ("BR", "pub record BadR : Type 0 where\n  pub f1 : Type 5\n"),
    (
        "UR",
        "from BR use BadR\n\nabbrev pub ur : Type 1\nur = BadR\n",
    ),
    (
        "MU",
        "from A use good, bad\n\nmutual\n  abbrev pub m1 : Type 1\n  m1 = good\n  abbrev pub m2 : Type 1\n  m2 = bad\n",
    ),
    ("UM", "from MU use m1\n\nabbrev pub um : Type 1\num = m1\n"),
    (
        "W",
        "from A use good, bad\n\nabbrev pub const2 : Type 1 → Type 1 → Type 1\nconst2 a b = a\n\nabbrev pub w : Type 1\nw = const2 h bad\n  where\n    h : Type 1\n    h = good\n",
    ),
    (
        "W2",
        "from A use good, bad\n\npub data B : Type 0 where\n  tt ff : B\n\nabbrev pub id1 : Type 1 → Type 1\nid1 a = a\n\nabbrev pub w2 : B → Type 1\nw2 tt = go good\n  where\n    go : Type 1 → Type 1\n    go a = id1 a\nw2 ff = bad\n",
    ),
    (
        "UW",
        "from W2 use id1\n\nabbrev pub uw : Type 1 → Type 1\nuw a = id1 a\n",
    ),
    (
        "UW2",
        "from W2 use w2, tt\nfrom W use w\n\nabbrev pub uw2 : Type 1\nuw2 = w2 tt\n\nabbrev pub uw3 : Type 1\nuw3 = w\n",
    ),
    ("P", "pub from A use bad, good\n"),
    ("UP", "from P use bad\n\nabbrev pub up : Type 1\nup = bad\n"),
    (
        "UP2",
        "from P use good\n\nabbrev pub up2 : Type 1\nup2 = good\n",
    ),
];

/// Over each kind of row that stands for nothing in the kernel, a run says what a fresh run says: from nothing; with nothing edited, where all but the modules with a refusal of their own stand;
/// and with a comment in every reader, so that each is made from its text over the file in part beneath it. No module with a refusal of its own is ever taken from its file. With `--allow-holes` as without it.
#[test]
fn readers_over_every_kind_of_refused_declaration_say_what_a_fresh_run_says() {
    readers_over_every_kind("kinds", plainly, false);
    readers_over_every_kind("kinds-flag", allow_holes, true);
}

/// `flag`: refused bodies stand in, so that what uses them is checked.
fn readers_over_every_kind(test: &str, under: Under, flag: bool) {
    let mut w = World::memory(test, &KINDS);
    let roots = names(&KINDS);
    w.run_under(&roots, under);
    // which modules have a refusal of their own is read off what lies there
    let own: Vec<&str> = (roots.into_iter())
        .filter(|name| !head(&w, name).refused.is_empty())
        .collect();
    for name in ["A", "BD", "BR"] {
        assert!(
            own.contains(&name),
            "{name} has a refusal of its own: {own:?}"
        );
    }
    for name in [
        "UD", "UR", "UM", "UW", "P", "UP", "UP2", "SG", "USG", "SD", "USD", "SR", "USR",
    ] {
        assert!(flag || !own.contains(&name), "{name} has none: {own:?}");
    }
    for run in 2..=3 {
        let said = told(&w.run_under(&roots, under));
        for (name, how) in &said {
            match own.contains(&name.as_str()) {
                true => assert_eq!(*how, Refused, "{name}, run {run}: {said:?}"),
                false => assert!(stands(*how), "{name}, run {run}: {said:?}"),
            }
        }
        assert_eq!(of(&said, "UD"), StandsInPart, "run {run}");
        assert_eq!(of(&said, "UR"), StandsInPart, "run {run}");
        if flag {
            continue;
        }
        assert_eq!(of(&said, "UP"), StandsInPart, "run {run}");
        for name in ["SG", "USG", "SD", "USD", "SR", "USR"] {
            assert_eq!(of(&said, name), StandsInPart, "{name}, run {run}");
        }
        assert_eq!(of(&said, "UW"), Stands, "run {run}");
        assert_eq!(of(&said, "UP2"), Stands, "run {run}");
    }
    let readers = [
        "UD", "UR", "UM", "UW", "UW2", "UP", "UP2", "USG", "USD", "USR",
    ];
    for (name, text) in KINDS.iter().filter(|(name, _)| readers.contains(name)) {
        w.set(name, &commented(text));
    }
    let said = told(&w.run_under(&roots, under));
    for name in readers {
        assert!(
            matches!(of(&said, name), Made | Refused),
            "{name}: {said:?}"
        );
    }
    // and each of the lower modules in turn gets a comment, so that its readers are judged by their reads against what it shows now
    for (name, text) in KINDS.iter().filter(|(name, _)| !readers.contains(name)) {
        w.set(name, &commented(text));
        let said = told(&w.run_under(&roots, under));
        for reader in readers {
            assert!(
                stands(of(&said, reader)) || kept(of(&said, reader)) || own.contains(&reader),
                "a comment in {name}: {reader} is made again: {said:?}"
            );
        }
    }
}

/// A skip whose CAUSE changes its kind. `bad` is refused by its type; then by the scope check, for a name that is nowhere; then it has a hole; then it is gone from the text; then it is
/// private. Each time what rests on it says what a fresh run says, which [`World::run`] holds.
#[test]
fn a_skip_whose_cause_changes_is_told_as_a_fresh_run_tells_it() {
    let mut w = World::memory("cause", &LOOP);
    let roots = names(&LOOP);
    let texts = [
        FAILS.replace("bad = Type 0", "bad = nowhere"),
        FAILS.replace("bad = Type 0", "bad = ?"),
        FAILS.replace("abbrev pub bad : Type 0\nbad = Type 0\n\n", ""),
        FAILS.replace("abbrev pub bad", "abbrev bad"),
        FAILS.to_string(),
        FAILS.replace("abbrev pub bad : Type 0", "abbrev pub bad : nowhere"),
        FAILS.replace(
            "abbrev pub bad : Type 0\nbad = Type 0",
            "pub data bad : Type 0 where\n  c : Type 5 → bad",
        ),
        MENDED.to_string(),
    ];
    w.run(&roots);
    w.run(&roots);
    for text in &texts {
        w.set("A", text);
        let said = w.run(&roots);
        assert!(!stands(of(&said, "A")) && of(&said, "D") == Stands);
        // (and at rest)
        w.run(&roots);
        w.run(&roots);
    }
}

/// What a skipped declaration's elaboration went through on its way to the skip is among its module's reads. `r` is skipped at its last argument; before that its check has unfolded `m`, and
/// through it `n`, two modules away, to see that `U` has the type `m`. When `n` is no longer an abbreviation, that argument is ill-typed, and `r` is rejected on its own account. A kept skip
/// would hide that.
#[test]
fn a_kept_skip_goes_stale_with_what_its_elaboration_went_through() {
    let n = "abbrev pub n : Type 1\nn = Type 0\n";
    let texts = [
        ("A", FAILS),
        ("N", n),
        ("E", "from N use n\n\nabbrev pub m : Type 1\nm = n\n"),
        (
            "R",
            "from E use m\nfrom A use bad\n\npub data U : Type 0 where\n  u : U\n\nabbrev pub pick : (A : Type 1) → A → Type 1 → Type 1\npick A a b = b\n\nabbrev pub r : Type 1\nr = pick m U bad\n",
        ),
    ];
    let mut w = World::memory("went-through", &texts);
    let roots = names(&texts);
    w.run(&roots);
    assert_eq!(of(&w.run(&roots), "R"), StandsInPart);
    w.set("N", "pub n : Type 1\nn = Type 0\n");
    let c = w.run_under(&roots, plainly);
    assert_eq!(of(&told(&c), "R"), Refused);
    w.set("N", n);
    w.run(&roots);
    assert_eq!(of(&w.run(&roots), "R"), StandsInPart);
}

/// A MEND IN THE MIDDLE OF A MODULE. A definition's number is its place among its module's definitions in the order of admission, so when `mid` comes to be admitted, the definitions after
/// it shift their places; and which of two definitions is unfolded first goes by their places. The readers compare `before` and `after`, which lie on the two sides of it, with one another and
/// with a definition of another module. They read nothing of `mid`, so they are kept through the mend and through the break. One of them then gets a comment, and is made from its text. All say what a fresh run
/// says, and take the steps that it takes: [`World::run`] holds the rows that are amiss to that, and this test the rows that are admitted.
#[test]
fn a_mend_in_the_middle_of_a_module_moves_nothing_above_it() {
    let nat = "pub data N : Type 0 where\n  z : N\n  s : N → N\n";
    let low = |mid: &str| {
        format!(
            "from T use N, z, s\n\nunfoldable pub before : N → N\nbefore n = s n\n\npub mid : N\nmid = {mid}\n\nunfoldable pub after : N → N\nafter n = s n\n\nunfoldable pub last : N → N\nunfolding after\nlast n = after n\n"
        )
    };
    let other = "from T use N, z, s\n\nunfoldable pub beside : N → N\nbeside n = s n\n";
    let reader = "from T use N, z, s\nfrom Low use before, after, last\nfrom Other use beside\n\npub p1 : Id N (before (s z)) (after (s z))\nunfolding before after\np1 = refl\n\npub p2 : Id N (last (s z)) (beside (s z))\nunfolding last after beside\np2 = refl\n\npub p3 : Id N (beside (s z)) (before (s z))\nunfolding beside before\np3 = refl\n";
    let waits = "from T use N\nfrom Low use mid, after\n\npub uses-mid : N\nuses-mid = after mid\n";
    let texts = [
        ("T", nat),
        ("Low", &*low("N")),
        ("Other", other),
        ("Reader", reader),
        ("Reader2", reader),
        ("Waits", waits),
    ];
    let mut w = World::memory("middle", &texts);
    let roots = names(&texts);
    // the steps of every row of a module that the run made from its text, held to a fresh run's
    let steps_as_fresh = |w: &World, c: &LibraryChecked| {
        let fresh = w.fresh(&roots, plainly);
        for m in c
            .modules
            .iter()
            .filter(|m| m.origin.taken_from_its_file().is_none())
        {
            let rows = |m: &ModuleReport| -> Vec<_> {
                (m.decls.iter())
                    .map(|d| {
                        (
                            d.name.clone(),
                            d.status,
                            d.steps.elaboration,
                            d.steps.kernel,
                        )
                    })
                    .collect()
            };
            assert_eq!(
                rows(m),
                rows(fresh.module(&m.name).expect("reported")),
                "{}",
                m.name
            );
        }
    };
    let c = w.run_under(&roots, plainly);
    assert_eq!(
        (
            of(&told(&c), "Low"),
            of(&told(&c), "Reader"),
            of(&told(&c), "Waits")
        ),
        (Refused, Made, Refused),
        "PREMISE: the readers are admitted over the refusal: {:?}",
        told(&c)
    );
    assert_eq!(of(&w.run(&roots), "Waits"), StandsInPart);
    for (mid, mended) in [("s z", true), ("N", false), ("z", true), ("N", false)] {
        w.set("Low", &low(mid));
        let c = w.run_under(&roots, plainly);
        let said = told(&c);
        assert_eq!(c.accepted(), mended, "{said:?}");
        assert!(
            stands(of(&said, "Reader")) && stands(of(&said, "Reader2")),
            "{said:?}"
        );
        assert_eq!(
            of(&said, "Waits"),
            if mended { Made } else { Refused },
            "{said:?}"
        );
        steps_as_fresh(&w, &c);
        // one reader is made from its text over what lies there now
        let now = if mended {
            commented(reader)
        } else {
            reader.to_string()
        };
        w.set("Reader2", &now);
        let c = w.run_under(&roots, plainly);
        assert_eq!(of(&told(&c), "Reader2"), Made);
        steps_as_fresh(&w, &c);
        w.run(&roots);
    }
}

// ------------------------------------------------------------------------------------------------ the rows, on every road

/// EVERY ROAD BRINGS THE ROWS. A module that is taken from a file in part can come in three ways: it stands as judged, and its report is made from the record; it is visited and left
/// unopened, and its report is made from the head of its file; or it is loaded, for a caller that wants the session. Its report is the same on all three: the same rows, field by field, the
/// same origin, verdict and "only waits". The rows say what the run that elaborated the module said. And what is read over all the modules together is the same: whether the run is accepted, its verdict,
/// and each module's verdict among the others.
#[test]
fn a_module_taken_from_a_file_in_part_has_its_rows_on_every_road() {
    let w = World::memory("roads", &LOOP);
    let roots = names(&LOOP);
    let cold = w.run_under(&roots, plainly);
    let roads = [
        (w.with_the_record(&roots, plainly).checked, StandsInPart),
        (
            w.without_the_record(&roots, plainly).checked,
            UnopenedInPart,
        ),
        (
            w.with_the_record(&roots, session_wanted).checked,
            LoadedInPart,
        ),
    ];
    let whole = |c: &LibraryChecked| {
        let among = crate::session::verdicts_among(&c.modules);
        let among: BTreeMap<String, Verdict> =
            (c.modules.iter().map(|m| m.name.clone()).zip(among)).collect();
        (c.accepted(), Verdict::of_file(&[], None, &c.modules), among)
    };
    assert_eq!(whole(&cold).1, Verdict::RejectedUser);
    for (c, road) in &roads {
        assert_eq!(whole(c), whole(&cold), "{road:?}");
    }
    for (name, rows) in [("S", 1), ("S1", 2), ("K2", 1)] {
        let first = cold.module(name).expect("reported");
        let [stood, ..] = &roads;
        let stood = stood.0.module(name).expect("reported");
        assert_eq!(stood.decls.len(), rows, "{name}");
        for (c, road) in &roads {
            let m = c.module(name).expect("reported");
            assert_eq!(how(m), *road, "{name}");
            assert_eq!(
                amiss(m),
                amiss(first),
                "{name}, {road:?}: as the run that elaborated it"
            );
            assert_eq!(
                format!("{:?}", m.decls),
                format!("{:?}", stood.decls),
                "{name}, {road:?}: as where it stands"
            );
            assert_eq!(m.origin, stood.origin, "{name}, {road:?}");
            assert_eq!(
                (m.verdict(), m.only_waiting(), m.accepted()),
                (Verdict::RejectedUser, true, false),
                "{name}, {road:?}"
            );
            assert!(
                m.decls
                    .iter()
                    .all(|d| d.status == Status::Skipped && !d.errors.is_empty()),
                "{name}, {road:?}"
            );
        }
    }
    // what the origin counts is what was admitted
    let counted = |name: &str| match roads[0].0.module(name).expect("reported").origin {
        ModuleOrigin::ArtifactInPart { declarations, .. } => declarations,
        ref other => panic!("{name}: {other:?}"),
    };
    assert_eq!((counted("S"), counted("S1"), counted("K2")), (1, 1, 0));
}

/// So too for a module that is no root: it never stands, and is visited below the root that asks for it.
#[test]
fn a_module_that_is_no_root_has_its_rows_too() {
    let w = World::memory("no-root", &LOOP);
    let cold = w.run_under(&["K2", "K"], plainly);
    for run in 2..=3 {
        let c = w.run_under(&["K2", "K"], plainly);
        assert_eq!(
            by_name(&told(&c)),
            so(&[
                ("A", Refused),
                ("S", UnopenedInPart),
                ("K2", StandsInPart),
                ("K", Stands)
            ]),
            "run {run}"
        );
        for name in ["A", "S", "K2"] {
            let (now, first) = (c.module(name), cold.module(name));
            assert_eq!(
                amiss(now.expect("reported")),
                amiss(first.expect("reported")),
                "{name}"
            );
        }
    }
}

/// So too for a module that A PLUG-IN FILLS, whose declarations stand in no text: the place of a skip, and of the mention that it refuses, is a ticket, which the file keeps by its number and the
/// report hands back with the plug-in's own handle. `G.Given` cites `A.good` and `A.bad`. While `bad` is refused it stands in part, and the plug-in is not asked to fill it; a text above it that uses what was admitted
/// of it stands whole. The mend has it filled again.
#[test]
fn a_module_that_a_plugin_fills_stands_in_part_with_its_rows_at_their_tickets() {
    let plugin = Given {
        cites: true,
        ..Given::new("this test", true)
    };
    let asked = Arc::clone(&plugin.asked);
    let texts = [
        ("A", FAILS),
        ("User", "pub u : Type 1\nu = G.Given.tie-good\n"),
        ("Waits", "pub v : Type 1\nv = G.Given.tie-bad\n"),
    ];
    let roots = ["A", "G.Given", "User", "Waits"];
    let mut w = World::plugged("filled", &texts, plugin);
    let cold = w.run_under(&roots, plainly);
    assert_eq!(
        by_name(&told(&cold)),
        so(&[
            ("A", Refused),
            ("G.Given", Refused),
            ("User", Made),
            ("Waits", Refused)
        ])
    );
    let handle_of_the_skip = |c: &LibraryChecked| {
        let m = c.module("G.Given").expect("reported");
        let [row] = &m
            .decls
            .iter()
            .filter(|d| d.status == Status::Skipped)
            .collect::<Vec<_>>()[..]
        else {
            panic!("one skip: {:?}", m.decls)
        };
        assert_eq!(row.name, "tie-bad");
        (
            format!("{:?}", m.placed(row.span)),
            format!("{:?}", m.placed(row.errors[0].span)),
        )
    };
    let first = handle_of_the_skip(&cold);
    assert!(
        first.0.contains("11"),
        "PREMISE: the plug-in's handle for that place: {first:?}"
    );
    for run in 2..=3 {
        asked.lock().expect("not poisoned").clear();
        let c = w.with_the_record(&roots, plainly).checked;
        // (It is asked for the module, of which the row's places are places, as for any module of which a standing report has something to say. It is not asked to fill it.)
        assert!(
            !asked
                .lock()
                .expect("not poisoned")
                .contains(&"fill G.Given".to_string()),
            "run {run}: the plug-in is asked to fill a module that stands"
        );
        assert_eq!(
            by_name(&told(&c)),
            so(&[
                ("A", Refused),
                ("G.Given", StandsInPart),
                ("User", Stands),
                ("Waits", StandsInPart)
            ]),
            "run {run}"
        );
        assert_eq!(handle_of_the_skip(&c), first, "run {run}");
        w.without_the_record(&roots, plainly);
    }
    // (the three roads, held to one another and to a fresh run)
    assert_eq!(handle_of_the_skip(&w.run_under(&roots, plainly)), first);
    assert_eq!(
        handle_of_the_skip(&w.run_under(&roots, session_wanted)),
        first
    );
    w.set("A", MENDED);
    let c = w.run_under(&roots, plainly);
    assert!(c.accepted(), "{:?}", told(&c));
    assert_eq!(of(&told(&c), "G.Given"), Made);
}

/// [`ModuleReport::over_a_file_in_part`]: whether the module's own checked file, whole or not, rests on a file in part at any remove. `A` is in part, and rests on nothing. All that reaches it says
/// so: by a `use` line, by a whole path alone, or through another module; admitted whole or not. A module beside them does not. It is the same in the run that writes the files and on each of the
/// three roads by which they are taken. With the mend it is false of all, in that very run.
#[test]
fn a_report_says_whether_its_file_rests_on_a_file_in_part() {
    let mut texts = LOOP.to_vec();
    texts.extend([
        ("QQ", "from Q use q\n\nabbrev pub qq : Type 1\nqq = q\n"),
        ("ByAPath", "abbrev pub c : Type 1\nc = A.good\n"),
        ("Above", "abbrev pub cc : Type 1\ncc = ByAPath.c\n"),
    ]);
    let roots: Vec<&str> = texts.iter().map(|(name, _)| *name).collect();
    let mut w = World::memory("rests-on", &texts);
    let resting = |c: &LibraryChecked| -> Vec<String> {
        let resting = c.modules.iter().filter(|m| m.over_a_file_in_part);
        let mut names: Vec<String> = resting.map(|m| m.name.clone()).collect();
        names.sort();
        names
    };
    let above = ["Above", "ByAPath", "I", "K", "K2", "Q", "QQ", "S", "S1"];
    assert_eq!(
        resting(&w.run_under(&roots, plainly)),
        above,
        "from nothing"
    );
    assert_eq!(
        resting(&w.with_the_record(&roots, plainly).checked),
        above,
        "standing"
    );
    assert_eq!(
        resting(&w.without_the_record(&roots, plainly).checked),
        above,
        "unopened"
    );
    assert_eq!(
        resting(&w.with_the_record(&roots, session_wanted).checked),
        above,
        "loaded"
    );
    // (a root alone: what is said of it does not turn on who else is asked for)
    assert_eq!(resting(&w.run_under(&["QQ"], plainly)), ["Q", "QQ"]);
    assert_eq!(resting(&w.run_under(&["QQ"], plainly)), ["Q", "QQ"]);
    w.set("A", MENDED);
    for run in 1..=3 {
        assert!(
            resting(&w.run_under(&roots, plainly)).is_empty(),
            "mended, run {run}"
        );
    }
    w.set("A", FAILS);
    for run in 1..=3 {
        assert_eq!(
            resting(&w.run_under(&roots, plainly)),
            above,
            "broken again, run {run}"
        );
    }
}

/// The same across libraries: a module of `app` over a module of its dependency `base` that is not admitted whole.
#[test]
fn a_file_rests_on_a_file_in_part_of_another_library() {
    let mut w = World::disk(
        "rests-on-a-dependency",
        "antt-project.json",
        "app",
        &[
            (
                "antt-project.json",
                r#"{"name": "app", "src": "app", "mounts": {"base": "base"}}"#,
            ),
            ("base/antt-project.json", r#"{"name": "base", "src": "."}"#),
            ("base/Lib.antt", "pub mod A\n"),
            ("base/A.antt", FAILS),
            (
                "app/Lib.antt",
                "pub mod Q\npub mod QQ\npub mod S\npub mod D\n",
            ),
            ("app/Q.antt", &USES_GOOD.replace("from A ", "from base.A ")),
            (
                "app/QQ.antt",
                "from app.Q use q\n\nabbrev pub qq : Type 1\nqq = q\n",
            ),
            ("app/S.antt", &USES_BAD.replace("from A ", "from base.A ")),
            ("app/D.antt", D),
        ],
    );
    let roots = ["app.Q", "app.QQ", "app.S", "app.D"];
    for run in 1..=3 {
        let c = w.run_under(&roots, plainly);
        for (name, rests) in [
            ("base.A", false),
            ("app.Q", true),
            ("app.QQ", true),
            ("app.S", true),
            ("app.D", false),
        ] {
            let m = c.module(name).expect("reported");
            assert_eq!(m.over_a_file_in_part, rests, "{name}, run {run}");
        }
        if run > 1 {
            let said = told(&c);
            assert_eq!(
                (of(&said, "base.A"), of(&said, "app.QQ"), of(&said, "app.S")),
                (Refused, Stands, StandsInPart),
