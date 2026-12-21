// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The roots that wait above an edit. [`World::run`] holds each root that is not visited to a visit, which must take its file, and to a fresh run.

use super::*;

/// A chain over `Low`. `Mid` names `v` and does not unfold it; `Top` reads `Mid` alone; `Sees` goes by the body of `w`.
const LOW: &str = "pub data N : Type 0 where\n  z : N\n  s : N → N\n\npub v : N\nv = z\n\nabbrev pub w : N\nw = z\n";
const MID: &str = "from Low use N, v\n\npub m : N\nm = v\n";
const TOP: &str = "from Mid use m\nfrom Low use N\n\npub t : N\nt = m\n";
const SEES: &str = "from Low use N, z, w\n\npub p : Id N w z\np = refl\n";
const CHAIN: [&str; 4] = ["Low", "Mid", "Top", "Sees"];

fn chain(test: &str) -> World {
    let w = World::memory(
        test,
        &[("Low", LOW), ("Mid", MID), ("Top", TOP), ("Sees", SEES)],
    );
    w.settle(&CHAIN);
    w
}

/// An edit stops at the modules that read nothing which it moves. What holds is not read beneath a later edit.
#[test]
fn an_edit_stops_where_nothing_that_was_read_has_moved() {
    let mut w = chain("above-stops");
    w.set("Low", &LOW.replace("v = z", "v = s z"));
    let c = w.run_under(&CHAIN, plainly);
    assert_eq!(c.stood, ["Mid", "Top", "Sees"]);
    assert_eq!(w.run(&CHAIN), all(&CHAIN, Stands));
    w.set("Low", &LOW.replace("w = z", "w = s z"));
    w.set("Top", &format!("{TOP}-- a comment\n"));
    let c = w.run_under(&CHAIN, plainly);
    assert_eq!((of(&told(&c), "Sees"), c.unread), (Refused, 1));
    assert!(c.first_attempt.is_none());
}

/// A run that was asked for `Low` alone has renewed its line. The lines above were not made over that one.
#[test]
fn nothing_holds_over_a_line_that_another_run_has_renewed() {
    let mut w = chain("above-renewed");
    w.set("Low", &LOW.replace("w = z", "w = s z"));
    w.run(&["Low"]);
    let said = w.run(&CHAIN);
    assert!(
        of(&said, "Sees") == Refused && kept(of(&said, "Mid")),
        "{said:?}"
    );
}

/// `Mid` comes to import a module more: what stands above holds, unless it now reaches another library. `Mid` loses the import: all above is visited, also where a run for `Mid` alone came first.
#[test]
fn an_import_that_comes_or_goes_beneath() {
    let named = |text: &str| text.replace("from ", "from l.");
    let (mid, top) = (named(MID), named(TOP));
    let over = "from l.Top use t\nfrom l.Low use N\n\npub o : N\no = t\n";
    let roots = ["l.Low", "l.More", "x.Else", "l.Mid", "l.Top", "l.Over"];
    let texts = [LOW, D, D, &mid, &top, over];
    let mut w = World::memory(
        "above-imports",
        &roots.into_iter().zip(texts).collect::<Vec<_>>(),
    );
    w.settle(&roots);
    let with = |module: &str| format!("from {module} use U, u\n{mid}\nk : U\nk = u\n");
    for (text, alone, held) in [
        (with("l.More"), false, true),
        (mid.clone(), false, false),
        (with("l.More"), false, true),
        (mid.clone(), true, false),
        (with("x.Else"), false, false),
    ] {
        w.set("l.Mid", &text);
        if alone {
            w.run(&["l.Mid"]);
        }
        let said = w.run(&roots);
        let above = ["l.Top", "l.Over"].map(|name| stands(of(&said, name)));
        assert_eq!(above, [held; 2], "{text}: {said:?}");
    }
}

/// An import that comes is no loss, also if its module is new.
#[test]
fn a_new_module_beneath_unseats_nothing() {
    let named = |text: &str| text.replace("from ", "from l.");
    let texts = [
        ("l.Low", LOW),
        ("l.Mid", &named(MID)),
        ("l.Top", &named(TOP)),
    ];
    let mut w = World::memory("above-new", &texts);
    w.settle(&["l.Low", "l.Mid", "l.Top"]);
    w.set("l.New", D);
    w.set(
        "l.Mid",
        &format!("from l.New use U, u\n{}\nk : U\nk = u\n", named(MID)),
    );
    let c = w.run_under(&["l.Low", "l.New", "l.Mid", "l.Top"], plainly);
    assert_eq!(c.stood, ["l.Top"]);
}

/// Nothing is fetched for a line that may be stale. `M` looked at `Q`, which is no root, through a row of `Face`. One edit points the row elsewhere and breaks `Q`.
#[test]
fn a_module_that_is_no_root_is_not_fetched_for_a_root_that_waits() {
    let q = "pub x : Type 1\nx = Type 0\n";
    let m = "from l.Face.R use x\n\npub m : Type 1\nm = x\n";
    let texts = [
        ("l.Q", q),
        ("l.Q2", q),
        ("l.Face", "pub use l.Q as R\n"),
        ("l.M", m),
    ];
    for roots in [&["l.Face", "l.M"][..], &["l.M"]] {
        let mut w = World::memory("above-stale", &texts);
        w.settle(roots);
        w.set("l.Face", "pub use l.Q2 as R\n");
        w.set("l.Q", "pub x : Type 0\nx = Type 0\n");
        let c = w.run_under(roots, plainly);
        assert!(c.accepted() && c.opened_for_nothing.is_empty());
    }
}

/// Two rows change places, and no import comes or goes. `M` goes through one of them, by a leaf that it does not use, to a child that is broken behind the other.
#[test]
fn a_row_that_comes_to_denote_another_module_unseats_what_goes_through_it() {
    let face = |a: &str, b: &str| format!("pub use l.P as {a}\npub use l.Q as {b}\n");
    let (x, broken) = (
        "pub x : Type 1\nx = Type 0\n",
        "pub x : Type 0\nx = Type 0\n",
    );
    let texts = [
        ("l.P", "pub mod C\n"),
        ("l.P.C", x),
        ("l.Q", "pub mod C\n"),
        ("l.Q.C", broken),
        ("l.Face", &face("R", "S")),
        ("l.M", "from l.Face.R.C use x\n"),
    ];
    let mut w = World::memory("above-rows", &texts);
    let roots = ["l.P", "l.P.C", "l.Q", "l.Face", "l.M"];
    w.settle(&roots);
    w.set("l.Face", &face("S", "R"));
    assert!(!w.run_under(&roots, plainly).accepted());
}

/// A note of `user.Main` shows a name that is out of its reach. A module two imports down comes to pass that name on.
#[test]
fn a_note_follows_what_a_module_further_down_passes_on() {
    let home = "pub data T : Type 0 where\n  t0 : T\n\ninfix 4 ◌≡◌\nabbrev pub ◌≡◌ : T → T → Type 0\n◌≡◌ a b = (i : 𝕀) → T [ i = 0 ↦ a | i = 1 ↦ b ]\n\n\
                pub P : T → T\nP x = x\n\npub law : (x : T) → P x ≡ x\nunfolding P\nlaw x = λ _. x\n";
    let shapes = "pub from home.A use T, ◌≡◌, law, P\nuse home.A as A\n\nabbrev pub G : (R : T → T → Type 0) (a b : T) → Type 0\nG R a b = R (A.P a) (A.P b)\n\n\
                  abbrev pub H : (R : T → T → Type 0) (a b : T) → Type 0\nH R a b = R a (A.P b)\n";
    let main = "from face.S use T, law, G, H\nfrom face.More use other\n\nabbrev k : T\nk = other\n\n\
                abbrev first : (R : T → T → Type 0) (a b : T) → H R a b → G R a b\nfirst R a b h = rw law h\n";
    let deep = "from home.A use T, t0\n\npub d : T\nd = t0\n";
    let laid = [
        ("home/antt-project.json", r#"{"name": "home", "src": "."}"#),
        (
            "face/antt-project.json",
            r#"{"name": "face", "src": ".", "mounts": {"home": "../home"}}"#,
        ),
        (
            "antt-project.json",
            r#"{"name": "user", "src": "user", "mounts": {"face": "face"}}"#,
        ),
        ("home/Lib.antt", "pub mod A\n"),
        ("home/A.antt", home),
        ("face/Lib.antt", "pub mod S\npub mod More\npub mod D\n"),
        ("face/S.antt", shapes),
        (
            "face/More.antt",
            "from home.A use T\nfrom face.D use d\n\npub other : T\nother = d\n",
        ),
        ("face/D.antt", deep),
        ("user/Lib.antt", "pub mod Main\n"),
        ("user/Main.antt", main),
    ];
    let mut w = World::disk("above-written", "antt-project.json", "user", &laid);
    w.texts = Texts::Project(w.at("antt-project.json"));
    w.run(&[]);
    w.set("face/D.antt", &format!("{deep}-- a comment\n"));
    assert_eq!(of(&w.run(&[]), "user.Main"), Stands);
    w.set("face/D.antt", &format!("pub from home.A use P\n{deep}"));
    assert_eq!(of(&w.run(&[]), "user.Main"), Made);
}

/// A note of `Main` shows a name that is out of its reach, until a host's table tells of a module that passes it on. The table unseats `Main` alone, also where an edit beneath comes with it.
#[test]
fn a_table_that_comes_unseats_only_what_writes_names() {
    fn with_a_table(opts: CheckOptions) -> CheckOptions {
        let row = crate::passes::Row {
            module: "Up.A".into(),
            item: Some("P".into()),
            holder: "face.F".into(),
            private_to: None,
            unfoldable: false,
            gives_its_levels: false,
            spelling: "P".into(),
        };
        let passes = vec![crate::passes::Table::Bytes(
            crate::passes::table([row]).into(),
        )];
        CheckOptions { passes, ..opts }
    }
    fn and_another(opts: CheckOptions) -> CheckOptions {
        let mut opts = with_a_table(opts);
        (opts.passes).push(crate::passes::Table::Bytes(crate::passes::table([]).into()));
        opts
    }
    let a = "pub data T : Type 0 where\n  t0 : T\n\ninfix 4 ◌≡◌\nabbrev pub ◌≡◌ : T → T → Type 0\n◌≡◌ a b = (i : 𝕀) → T [ i = 0 ↦ a | i = 1 ↦ b ]\n\n\
             pub P : T → T\nP x = x\n\npub law : (x : T) → P x ≡ x\nunfolding P\nlaw x = λ _. x\n\n\
             abbrev pub G : (R : T → T → Type 0) (a b : T) → Type 0\nG R a b = R (P a) (P b)\n\nabbrev pub H : (R : T → T → Type 0) (a b : T) → Type 0\nH R a b = R a (P b)\n";
    let main = "from Up use T, law, G, H\n\nabbrev first : (R : T → T → Type 0) (a b : T) → H R a b → G R a b\nfirst R a b h = rw law h\n";
    let up = "mod A\npub from Up.A use T, ◌≡◌, law, G, H\n";
    let (side, roots) = ("from Up use T\n", ["Up", "Up.A", "Main", "Side"]);
    for edit in ["", "-- a comment\n"] {
        let texts = [("Up", up), ("Up.A", a), ("Main", main), ("Side", side)];
        let mut w = World::memory("above-tables", &texts);
        w.settle(&roots);
        w.set("Up.A", &format!("{a}{edit}"));
        let said = told(&w.run_under(&roots, with_a_table));
        assert_eq!((of(&said, "Main"), of(&said, "Side")), (Made, Stands));
        // (and a table that leaves the answer alone costs one visit)
        let again =
            [and_another, and_another].map(|it| of(&told(&w.run_under(&roots, it)), "Main"));
        assert_eq!(again, [Unopened, Stands]);
    }
}

/// A failed attempt of a tactic is not worded, so it does not ask how a name is written. A table that gives the name another way leaves the module standing.
#[test]
fn a_table_does_not_unseat_a_module_for_an_attempt_that_failed() {
    fn with_a_table(opts: CheckOptions) -> CheckOptions {
        let row = crate::passes::Row {
            module: "O.Hid".into(),
            item: Some("T".into()),
            holder: "face.F".into(),
            private_to: None,
            unfoldable: false,
            gives_its_levels: false,
            spelling: "T".into(),
        };
        let passes = vec![crate::passes::Table::Bytes(
            crate::passes::table([row]).into(),
        )];
        CheckOptions { passes, ..opts }
    }
    let hid = "pub data T : Type 0 where\n  t : T\n";
    let o = "mod Hid\nfrom O.Hid use T, t\n\nabbrev pub U : Type 0\nU = T\n\npub v : T\nv = t\n\npub data E (A : Type 0) : A → Type 0 where\n";
    let p = "from O use E, v\n\nq : E _ v → E _ v\nq y = first_of (cc, search)\n";
    let roots = ["O.Hid", "O", "P"];
    let w = World::memory("no-words", &[("O.Hid", hid), ("O", o), ("P", p)]);
    w.settle(&roots);
    assert_eq!(of(&told(&w.run_under(&roots, with_a_table)), "P"), Stands);
}

/// A refusal that the record keeps, and a goal, follow a table too.
#[test]
fn a_kept_refusal_and_a_goal_follow_a_table() {
    fn with_a_table(opts: CheckOptions) -> CheckOptions {
        let row = crate::passes::Row {
            module: "Up.A".into(),
            item: Some("P".into()),
            holder: "face.F".into(),
            private_to: None,
            unfoldable: false,
            gives_its_levels: false,
            spelling: "P".into(),
        };
        let passes = vec![crate::passes::Table::Bytes(
            crate::passes::table([row]).into(),
        )];
        allow_holes(CheckOptions { passes, ..opts })
    }
    let a = "pub data T : Type 0 where\n  t0 : T\n\npub P : T → Type 0\nP x = T\n\nabbrev pub Q : T → Type 0\nQ x = P x\n";
    for body in ["x", "?"] {
        let main = format!("from Up use T, Q\n\nu : (x : T) → Q x\nu x = {body}\n");
        let up = "mod A\npub from Up.A use T, Q\n";
        let w = World::memory("above-words", &[("Up", up), ("Up.A", a), ("Main", &main)]);
        let rows = |under| {
            format!(
                "{:?}",
                w.run_under(&["Main"], under)
                    .module("Main")
                    .expect("reported")
                    .decls
            )
        };
        let said =
            [allow_holes, allow_holes, with_a_table].map(|under| rows(under).contains("face.F"));
        assert_eq!(said, [false, false, true], "{body}");
    }
}

/// A module that only passes a name on tells of an axiom that comes two modules down, as a root and beneath one.
#[test]
fn an_axiom_that_comes_beneath_reaches_what_passes_a_name_on() {
    let (face, top) = ("pub from Mid use m\n", "use Face\n");
    for roots in [&["Low", "Mid", "Face", "Top"][..], &["Top", "Low"]] {
        let texts = [("Low", LOW), ("Mid", MID), ("Face", face), ("Top", top)];
        let mut w = World::memory("above-axiom", &texts);
        w.settle(roots);
        w.set(
            "Low",
            &LOW.replace("pub v : N\nv = z", "axiom ax : N\n\npub v : N\nv = ax"),
        );
        let c = w.run_under(roots, plainly);
        assert_eq!(c.module("Face").expect("reported").rests_on.len(), 1);
    }
}

/// Which edge of a cycle fails goes by the order of the roots, whether a `use` line closes it or a path.
#[test]
fn a_cycle_is_told_as_a_run_over_all_roots_tells_it() {
    for closes in ["from Top use t\n", ""] {
        for roots in [
            CHAIN,
            ["Top", "Sees", "Mid", "Low"],
            ["Mid", "Low", "Top", "Sees"],
        ] {
            let mut w = chain("above-cycle");
            let name = if closes.is_empty() { "Top.t" } else { "t" };
            w.set("Low", &format!("{closes}{LOW}\nk : N\nk = {name}\n"));
            for _ in 0..2 {
                assert!(!w.run_under(&roots, plainly).accepted());
            }
            w.set("Low", LOW);
            assert!(w.run_under(&roots, plainly).accepted());
        }
    }
}

/// The same where the module that closes the cycle has waited for an edit beneath it.
#[test]
fn a_cycle_that_is_met_late_has_all_roots_read_in_their_order() {
    for roots in [CHAIN, ["Top", "Sees", "Mid", "Low"]] {
        let mut w = chain("above-cycle-late");
        w.set("Low", &format!("{LOW}-- a comment\n"));
        w.set("Mid", &format!("from Top use t\n{MID}"));
        let c = w.with_the_record(&roots, plainly).checked;
        assert!(c.first_attempt.is_some(), "PREMISE");
        let stops = |c: &LibraryChecked| -> Vec<_> {
            let stopped = c.modules.iter().map(|m| m.stopped.as_ref());
            (stopped.map(|e| Some(e?.words().into_owned()))).collect()
        };
        assert_eq!(stops(&c), stops(&w.fresh(&roots, plainly)));
        let next = w.with_the_record(&roots, plainly).checked;
        assert!(next.first_attempt.is_none());
        assert_eq!(stops(&next), stops(&c));
    }
}

/// Roots that waited and cannot be loaded are reported in the order of the roots.
#[test]
fn a_root_that_waited_and_cannot_be_loaded_keeps_its_place() {
