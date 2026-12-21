// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Parts that show names, and carry axioms and refusals.

use super::*;

type Library = Vec<(&'static str, String)>;

/// A library with a face: `Aa.Face` passes on a name and a module, has a `pub` child and a private one, and keeps a name to itself.
fn with_a_face(more: &str) -> Library {
    let face = format!(
        "pub from Aa.Nat use N, one\npub use Aa.More as more\nfrom Aa.Face.Hid use h\n\nabbrev pub top : N\ntop = h\n\nkept : N\nkept = one\n{more}"
    );
    let child = |name: &str| format!("from Aa.Nat use N, z\n\nabbrev pub {name} : N\n{name} = z\n");
    let mut texts = aa(AA_NAT);
    texts.push(("Aa.Face", face));
    texts.push(("Aa.Face.Kid", child("k")));
    texts.push(("Aa.Face.Hid", child("h")));
    texts
}

fn over_a_face(room: &Room, own: &'static str, face: Library, text: &str) -> Library {
    let roots: Vec<&str> = face.iter().map(|(name, _)| *name).collect();
    let a = step(room, "Aa", &roots, vec![("Aa", face.clone())], &[]);
    assert!(a.accepted(), "{}", brief(&a));
    let top: &'static str = format!("{own}.Top").leak();
    let of_it = vec![(top, text.to_string())];
    let handed = vec![("Aa", face), (own, of_it.clone())];
    let b = step(room, own, &[top], handed, &["Aa"]);
    assert!(b.accepted(), "{}", brief(&b));
    assert!(matches!(b.carried, Some(Ok(_))), "{:?}", b.carried);
    of_it
}

/// What `Cc.Top` is told over `Bb` with nothing of `Aa` at hand, and with all of it.
fn both_ways(room: &Room, face: &Library, b: &Library, text: &str) -> [String; 2] {
    [Vec::new(), face.clone()].map(|aa| {
        let below: &[&str] = if aa.is_empty() {
            &["Bb"]
        } else {
            &["Aa", "Bb"]
        };
        let c = vec![("Cc.Top", text.to_string())];
        let handed = vec![("Aa", aa), ("Bb", b.clone()), ("Cc", c)];
        let _ = std::fs::remove_dir_all(room.0.join("Cc"));
        let c = step(room, "Cc", &["Cc.Top"], handed, below);
        match c.accepted() {
            true => String::new(),
            false => brief(&c),
        }
    })
}

/// A module that a step passes on by `pub use` can be named through above it, as where the library is at hand: its names, the modules that it passes on, its `pub` children. And no more.
#[test]
fn a_module_that_is_passed_on_shows_its_names() {
    let (room, face) = (Room::new("shown"), with_a_face(""));
    let b = over_a_face(&room, "Bb", face.clone(), "pub use Aa.Face as f\n");
    for (term, taken) in [
        ("Bb.Top.f.top", true),
        ("Bb.Top.f.one", true),
        ("Bb.Top.f.more.idle", true),
        ("Bb.Top.f.Kid.k", true),
        ("Bb.Top.f.kept", false),
        ("Bb.Top.f.Hid.h", false),
        ("Bb.Top.f.more.one", false),
    ] {
        let (path, name) = term.rsplit_once('.').expect("a path");
        for text in [
            format!("x : Bb.Top.f.N\nx = {term}\n"),
            format!("from {path} use {name}\n\nx : Bb.Top.f.N\nx = {name}\n"),
        ] {
            let [parts, whole] = both_ways(&room, &face, &b, &text);
            assert_eq!(whole.is_empty(), taken, "PREMISE: {text}: {whole}");
            assert_eq!(parts.is_empty(), taken, "{text}: {parts}");
        }
    }
    // passed on once more, by a step that has the parts alone
    let c = vec![("Cc.Top", "pub use Bb.Top.f as g\n".to_string())];
    let handed = vec![("Aa", Vec::new()), ("Bb", b), ("Cc", c.clone())];
    let made = step(&room, "Cc", &["Cc.Top"], handed, &["Bb"]);
    assert!(made.accepted(), "{}", brief(&made));
    let d = "x : Cc.Top.g.N\nx = Cc.Top.g.Kid.k\n".to_string();
    let nothing = |root| (root, Vec::new());
    let d = vec![("Dd.Top", d)];
    let handed = vec![nothing("Aa"), nothing("Bb"), ("Cc", c), ("Dd", d)];
    let made = step(&room, "Dd", &["Dd.Top"], handed, &["Cc"]);
    assert!(made.accepted(), "{}", brief(&made));
}

/// A host may name a module to be shown. A private name that comes moves no byte of the part, and a `pub` one does; a kept file that looked for it is made again.
#[test]
fn what_is_shown_moves_with_the_pub_names_alone() {
    let carried = |more: &str, shows| {
        let room = Room::new("shown-moves");
        SHOWS.set(shows);
        over_a_face(&room, "Bb", with_a_face(more), "from Aa.Nat use N\n");
        SHOWS.set(None);
        files(&room.0.join("Bb").join("carried"))
    };
    let (private, public) = ("\nmine : N\nmine = one\n", "\npub ours : N\nours = one\n");
    let shown = carried("", Some("Aa.Face"));
    assert!(shown.len() > carried("", None).len());
    assert!(shown == carried(private, Some("Aa.Face")));
    assert!(shown != carried(public, Some("Aa.Face")));
    assert!(carried("", None) == carried(public, None));

    let room = Room::new("shown-kept");
    let c = vec![("Cc.Top", "x : Bb.Top.f.N\nx = Bb.Top.f.ours\n".to_string())];
    for (more, taken) in [(public, true), ("", false), (public, true)] {
        let b = over_a_face(&room, "Bb", with_a_face(more), "pub use Aa.Face as f\n");
        let handed = vec![("Aa", Vec::new()), ("Bb", b), ("Cc", c.clone())];
        let made = step(&room, "Cc", &["Cc.Top"], handed, &["Bb"]);
        assert_eq!(made.accepted(), taken, "{}", brief(&made));
    }
}

/// Two steps that show other names of one module were not made from one state of the sources. One that shows and one that does not go together.
#[test]
fn two_parts_that_show_other_names_are_refused() {
    let passes = "pub use Aa.Face as f\n";
    for (other, more, taken) in [
        (passes, "", true),
        ("from Aa.Face use top\n", "", true),
        (passes, "\npub ours : N\nours = one\n", false),
    ] {
        let room = Room::new("shown-twice");
        let b = over_a_face(&room, "Bb", with_a_face(""), passes);
        let d = over_a_face(&room, "Dd", with_a_face(more), other);
        let c = "use Dd.Top\n\nx : Bb.Top.f.N\nx = Bb.Top.f.top\n".to_string();
        let c = vec![("Cc.Top", c)];
        let handed = vec![("Aa", Vec::new()), ("Bb", b), ("Dd", d), ("Cc", c)];
        let made = step(&room, "Cc", &["Cc.Top"], handed, &["Bb", "Dd"]);
        let said = brief(&made);
        assert_eq!(made.accepted(), taken, "{said}");
        assert!(taken || said.contains(crate::carried::DISAGREE), "{said}");
    }
}

/// `Aa.Unstated` with the header `mods`; its child `In`, which has a `pub` child; and its child `Pass`, which passes on a name of `In` and that child.
fn with_a_child_to_hide(mods: &str) -> Library {
    let x = |name: &str| format!("pub from Aa.Nat use N, z\n\nabbrev pub {name} : N\n{name} = z\n");
    let pass = "pub from Aa.Unstated.In use x\npub use Aa.Unstated.In.Deep as deep\n";
    vec![
        ("Aa.Nat", HEAD.to_string()),
        ("Aa.Unstated", mods.to_string()),
        ("Aa.Unstated.In", format!("pub mod Deep\n{}", x("x"))),
        ("Aa.Unstated.In.Deep", x("y")),
        ("Aa.Unstated.Pass", pass.to_string()),
    ]
}

/// A part states the `mod` lines above its module that are not `pub`. So a path to a module that is shown, by the host's word or by a row, is refused as where the library is at hand; also two
/// steps up, where the part was made of a part.
#[test]
fn a_path_through_a_private_line_is_refused_over_parts_too() {
    for (mods, open) in [
        ("pub mod In\npub mod Pass\n", true),
        ("mod In\npub mod Pass\n", false),
    ] {
        let (room, face) = (Room::new("private-line"), with_a_child_to_hide(mods));
        let passes = "pub use Aa.Unstated.Pass as p\n";
        SHOWS.set(Some("Aa.Unstated.In"));
        let b = over_a_face(&room, "Bb", face.clone(), passes);
        let d = vec![("Dd.Top", "pub use Bb.Top.p as q\n".to_string())];
        let handed = vec![("Aa", Vec::new()), ("Bb", b.clone()), ("Dd", d.clone())];
        assert!(step(&room, "Dd", &["Dd.Top"], handed, &["Bb"]).accepted());
        SHOWS.set(None);
        for (text, taken) in [
            ("from Aa.Unstated.In use x\n", open),
            ("use Aa.Unstated.In.Deep as d\n", open),
            ("k : Aa.Unstated.In.N\nk = Aa.Unstated.In.x\n", open),
            ("k : Bb.Top.p.deep.N\nk = Aa.Unstated.In.Deep.y\n", open),
            ("k : Bb.Top.p.deep.N\nk = Bb.Top.p.deep.y\n", true),
        ] {
            let [over_parts, whole] = both_ways(&room, &face, &b, text);
            assert_eq!(whole.is_empty(), taken, "{mods}{text}{whole}");
            assert_eq!(over_parts.is_empty(), taken, "{mods}{text}{over_parts}");
        }
        let e = vec![("Ee.Top", "from Aa.Unstated.In.Deep use y\n".to_string())];
        let handed = vec![("Aa", vec![]), ("Bb", vec![]), ("Dd", d), ("Ee", e)];
        let two_up = step(&room, "Ee", &["Ee.Top"], handed, &["Dd"]);
        assert_eq!(two_up.accepted(), open, "{mods}{}", brief(&two_up));
    }
}

/// Where the first part beneath a child is damaged, the next one states the line.
#[test]
fn a_damaged_part_does_not_open_a_private_line() {
    let room = Room::new("private-damaged");
    let face = with_a_child_to_hide("mod In\npub mod Pass\n");
    SHOWS.set(Some("Aa.Unstated.In"));
    let b = over_a_face(&room, "Bb", face, "pub use Aa.Unstated.Pass as p\n");
    SHOWS.set(None);
    std::fs::write(room.0.join("Bb/carried/Aa.Unstated.In.oantt"), "").expect("written");
    let c = vec![("Cc.Top", "use Aa.Unstated.In.Deep as d\n".to_string())];
    let handed = vec![("Aa", Vec::new()), ("Bb", b), ("Cc", c)];
    assert!(!step(&room, "Cc", &["Cc.Top"], handed, &["Bb"]).accepted());
}

/// Where the line went private between two steps that carry parts beneath it, it counts as private, whichever directory comes first.
#[test]
fn a_line_that_one_of_two_parts_states_as_private_is_private() {
    let room = Room::new("private-once");
    let passes = "pub use Aa.Unstated.Pass as p\n";
    let [b, d] = [("Bb", "pub mod In\n"), ("Dd", "mod In\n")].map(|(own, line)| {
        let face = with_a_child_to_hide(&format!("{line}pub mod Pass\n"));
        over_a_face(&room, own, face, passes)
    });
    for below in [["Bb", "Dd"], ["Dd", "Bb"]] {
        let c = vec![("Cc.Top", "from Aa.Unstated.In.Deep use y\n".to_string())];
        let handed = vec![
            ("Aa", vec![]),
            ("Bb", b.clone()),
            ("Dd", d.clone()),
            ("Cc", c),
        ];
        let made = step_as(&room, "Cc", &["Cc.Top"], handed, &below, false);
        assert!(brief(&made).contains("is private to"), "{}", brief(&made));
    }
}

/// A part hands the line on through steps in which no path leads to its module.
#[test]
fn a_private_line_is_handed_on_from_step_to_step() {
    let room = Room::new("private-chain");
    let face = with_a_child_to_hide("mod In\npub mod Pass\n");
    let mut lower = over_a_face(&room, "Bb", face, "pub from Aa.Unstated.Pass use x\n");
    let mut absent = vec![("Aa", Vec::new())];
    for (below, own, top, text, taken) in [
        ("Bb", "Dd", "Dd.Top", "pub from Bb.Top use x\n", true),
        ("Dd", "Ee", "Ee.Top", "pub from Dd.Top use x\n", true),
        ("Ee", "Ff", "Ff.Top", "use Aa.Unstated.In\n", false),
    ] {
        let its = vec![(top, text.to_string())];
        let handed = [absent.clone(), vec![(below, lower), (own, its.clone())]].concat();
        let made = step(&room, own, &[top], handed, &[below]);
        assert_eq!(made.accepted(), taken, "{own}: {}", brief(&made));
        absent.push((below, Vec::new()));
        lower = its;
    }
}

/// A step that carries runs twice in one directory. Of a module of its own that stops in the second run, or is not checked in it, no file stays: a step above would take it for this run's verdict.
#[test]
fn a_step_leaves_no_file_of_which_it_states_nothing() {
    let room = Room::new("last-verdict");
    let of = |name: &str| format!("from Aa.Unstated.In use x, N\n\npub {name} : N\n{name} = x\n");
    let t = "from Aa.Unstated.Pass use x\n\nabbrev pub t : Aa.Nat.N\nt = x\n";
    let bb = vec![("Bb.S", of("s")), ("Bb.U", of("u")), ("Bb.T", t.into())];
    let run = |mods: &str, roots: &[&str]| {
        let face = with_a_child_to_hide(mods);
        let all: Vec<&str> = face.iter().map(|(name, _)| *name).collect();
        step(&room, "Aa", &all, vec![("Aa", face.clone())], &[]);
        let handed = vec![("Aa", face), ("Bb", bb.clone())];
        let made = step(&room, "Bb", roots, handed, &["Aa"]);
        assert!(matches!(made.carried, Some(Ok(_))), "{:?}", made.carried);
        ["S", "T", "U"].map(|name| room.0.join(format!("Bb/Bb.{name}.oantt")).exists())
    };
    let first = run("pub mod In\npub mod Pass\n", &["Bb.S", "Bb.T", "Bb.U"]);
    assert_eq!(first, [true; 3]);
    let second = run("mod In\npub mod Pass\n", &["Bb.S", "Bb.T"]);
    assert_eq!(second, [false, true, false]);
}

/// An axiom is carried with its row, and the step above lists it, and what rests on it, as where its module is at hand.
#[test]
fn an_axiom_is_carried_and_listed() {
    let room = Room::new("axiom");
    let face = with_a_face("\naxiom pub given : N\n\naxiom pub unused : N\n");
    let a_step = |own, text: &str, handed: Vec<(&'static str, Library)>, below: &[&str]| {
        let top: &'static str = format!("{own}.Top").leak();
        let of_it = vec![(top, text.to_string())];
        let handed = [handed, vec![(own, of_it.clone())]].concat();
        (step(&room, own, &[top], handed, below), of_it)
    };
    let roots: Vec<&str> = face.iter().map(|(name, _)| *name).collect();
    step(&room, "Aa", &roots, vec![("Aa", face.clone())], &[]);
    let b = "pub from Aa.Face use N\nfrom Aa.Face use given\n\nabbrev pub y : N\ny = given\n";
    let (made, b) = a_step("Bb", b, vec![("Aa", face)], &["Aa"]);
    assert!(matches!(made.carried, Some(Ok(_))), "{:?}", made.carried);
    let c = "from Bb.Top use N, y\n\nabbrev pub x : N\nx = y\n";
    let (made, _) = a_step("Cc", c, vec![("Aa", Vec::new()), ("Bb", b)], &["Bb"]);
    let names = |all: Vec<crate::session::ListedAxiom>| -> Vec<String> {
        all.iter().map(|axiom| axiom.whole_name()).collect()
    };
    assert_eq!(names(made.axioms()), ["Aa.Face.given"], "{}", brief(&made));
    assert_eq!(rested_on(&made, "Cc.Top"), ["Aa.Face.given"]);
    assert!(matches!(made.carried, Some(Ok(_))), "{:?}", made.carried);
}

/// A refusal stops no parts. The step above takes what was admitted of such a module, its own library's from the file in part and a lower one's from the part, and is told the refused names.
#[test]
fn what_was_admitted_beside_a_refusal_is_carried() {
    let room = Room::new("in-part");
    let half = |good: &str, is: &str, bad: &str| {
        format!("pub {good} : N\n{good} = {is}\n\npub {bad} : N\n{bad} = N\n")
    };
    let mut a = aa(AA_NAT);
    let uses = "from Aa.Nat use N, unread\n\n";
    a.push((
        "Aa.Half",
        format!("{uses}{}", half("good", "unread", "bad")),
    ));
    let roots = ["Aa.Nat", "Aa.More", "Aa.Half"];
    let made = step(&room, "Aa", &roots, vec![("Aa", a.clone())], &[]);
    assert!(!made.accepted() && matches!(made.carried, Some(Ok(_))));
    let uses = "pub from Aa.Nat use N\npub use Aa.Half as h\n\n";
    let b = vec![
        (
            "Bb.Half",
            format!("{uses}{}", half("fine", "h.good", "ill")),
        ),
        ("Bb.Stops", "from Aa.None use x\n".to_string()),
        (
            "Bb.Top",
            "from Bb.Half use N, fine\n\npub top : N\ntop = fine\n".to_string(),
        ),
    ];
    let (handed, roots) = (vec![("Aa", a), ("Bb", b.clone())], ["Bb.Top", "Bb.Stops"]);
    let made = step(&room, "Bb", &roots, handed, &["Aa"]);
    assert!(matches!(made.carried, Some(Ok(_))), "{:?}", made.carried);
    let c = "from Bb.Half use N, ill\nuse Bb.Half.h\n\nx : N\nx = Bb.Top.top\n\ny : N\ny = h.good\n\nv : N\nv = ill\n\nw : N\nw = h.bad\n";
    let c = vec![("Cc.Top", c.to_string())];
    let handed = vec![("Aa", Vec::new()), ("Bb", b), ("Cc", c)];
    HOLES.set(true);
    let made = step(&room, "Cc", &["Cc.Top"], handed.clone(), &["Bb"]);
    HOLES.set(false);
    let top = made.module("Cc.Top").expect("reported");
    let admitted = (top.decls.iter()).map(|d| d.status == crate::session::Status::Admitted);
    let admitted: Vec<bool> = admitted.collect();
    assert_eq!(admitted, [true, true, false, false], "{}", brief(&made));
    // (the file in part that this run wrote states no hole, so it serves the next)
    let made = step(&room, "Cc", &["Cc.Top"], handed, &["Bb"]);
    let rows = |module: &str| -> Vec<(&str, crate::session::Status)> {
        let report = made.module(module).expect("reported");
        (report.decls.iter().map(|d| (&*d.name, d.status))).collect()
    };
    use crate::session::Status::{Rejected, Skipped};
    let told = [("v", Skipped), ("w", Skipped)];
    assert_eq!(rows("Cc.Top"), told, "{}", brief(&made));
    assert_eq!(rows("Bb.Half"), [("ill", Rejected)]);
    assert_eq!(rows("Aa.Half"), [("bad", Rejected)]);
    for half in ["Aa.Half", "Bb.Half"] {
        let report = made.module(half).expect("reported");
        assert!(!report.only_waiting(), "the refusal is {half}'s own");
    }
    assert!(matches!(made.carried, Some(Ok(_))), "{:?}", made.carried);
}

/// A module that was stopped stops no parts either. What stands beside it is taken above. What imports it has no file, cannot be checked again without the library beneath, and is told so.
#[test]
fn a_module_that_was_stopped_below_stops_no_parts() {
    let room = Room::new("stopped");
    let mut a = aa(AA_NAT);
    a.push(("Aa.Stops", "pub from Aa.Nat use none\n".to_string()));
    let roots = ["Aa.Nat", "Aa.More", "Aa.Stops"];
    step(&room, "Aa", &roots, vec![("Aa", a.clone())], &[]);
    let by_a_path =
        "pub from Aa.Nat use N, one\n\npub fine : N\nfine = one\n\npub ill : N\nill = Aa.Stops.x\n";
    let b: Library = [
        ("Bb.Path", by_a_path),
        ("Bb.Over", "use Aa.Stops\n"),
        ("Bb.Names", "from Aa.Nat use unread\nuse Aa.Stops\n"),
        ("Bb.Own", "pub from Bb.Path use none\nuse Aa.Stops\n"),
    ]
    .map(|(name, text)| (name, text.to_string()))
    .into();
    let roots: Vec<&str> = b.iter().map(|(name, _)| *name).collect();
    let handed = vec![("Aa", a), ("Bb", b.clone())];
    // (a stop by a bug of antt's, or by a limit, is no error in a text)
    A_BUG_STOPS.set(Some("Aa.Stops"));
    let made = step(&room, "Bb", &roots, handed.clone(), &["Aa"]);
    A_BUG_STOPS.set(None);
    assert!(matches!(made.carried, Some(Err(_))), "{:?}", made.carried);
    let made = step(&room, "Bb", &roots, handed, &["Aa"]);
    assert_eq!(made.carried, Some(Ok(vec!["Aa.Nat".to_string()])));
    let c: Library = [
        ("Cc.Top", "from Bb.Path use N, fine\n\nx : N\nx = fine\n"),
        ("Cc.Over", "use Bb.Over\n"),
        ("Cc.Names", "use Bb.Names\n"),
        ("Cc.Own", "use Bb.Own\n"),
        ("Cc.Past", "from Aa.More use two\n"),
        ("Cc.Reached", "from Aa.More use two\n"),
        ("Cc.Reaches", "use Cc.Reached\n"),
    ]
    .map(|(name, text)| (name, text.to_string()))
    .into();
    let names = c.iter().map(|(name, _)| *name);
    let roots: Vec<&str> = names.filter(|name| *name != "Cc.Reached").collect();
    let handed = vec![("Aa", Vec::new()), ("Bb", b), ("Cc", c.clone())];
    // (a directory below may hold the check's own modules too, as where a library is split over steps)
    let below = ["Bb", "Bb=Cc"];
    let asked_for = step_as(&room, "Cd", &["Cc.Past"], handed.clone(), &below, false);
    let made = step(&room, "Cc", &roots, handed, &below);
    assert!(matches!(made.carried, Some(Ok(_))), "{:?}", made.carried);
    let report = |module: &str| made.module(module).expect("reported");
    assert!(report("Cc.Top").all_admitted(), "{}", brief(&made));
    let stopped = |module: &str| report(module).stopped.as_ref().expect("stopped").words();
    let not_carried = "module `Aa`: its library was not handed to this check, and no lower step of the build carried what is named here (its plug-in says: no module Aa)";
    let again = |module: &str, line: &str| {
        format!(
            "module `{module}` came from a lower step of the build with no usable checked file, and cannot be checked here without library `Aa`: {line}. See that step's output, or hand this check the library"
        )
    };
    let no_name = |module: &str, name: &str| {
        format!("module `{module}` has no `{name}` that can be named from here")
    };
    assert_eq!(stopped("Bb.Over"), again("Bb.Over", not_carried));
    assert_eq!(
        stopped("Cc.Over"),
        format!("module `Bb.Over`: has errors ({})", stopped("Bb.Over"))
    );
    let unread = no_name("Aa.Nat", "unread");
    assert_eq!(stopped("Bb.Names"), again("Bb.Names", &unread));
    // (a line that is refused for what is at hand, and a line of the check's own, are told as they are)
    assert!(stopped("Bb.Own").starts_with(&no_name("Bb.Path", "none")));
    assert_eq!(stopped("Cc.Reached"), not_carried);
    let past = asked_for.module("Cc.Past").and_then(|m| m.stopped.as_ref());
    assert_eq!(past.expect("stopped").words(), not_carried);
}

/// A lower file is held to each path into a library that is not at hand, if it looked at the module there.
#[test]
fn a_path_to_a_module_that_was_looked_at_is_asked() {
    let room = Room::new("looked-at");
    let text = "from Aa.Nat use N\n\npub x : N\nx = Aa.More.two\n";
    let b = over_a_face(&room, "Bb", with_a_face(""), text);
    std::fs::remove_file(room.0.join("Bb/carried/Aa.More.oantt")).expect("a part");
    let [said, _] = both_ways(&room, &with_a_face(""), &b, "use Bb.Top\n");
    let lost = "module Aa.More, which the text names by a path, has come or gone";
    assert!(said.contains(lost), "{said}");
}

/// A lower file with holes is of no use to a run that allows none. Such a run is not told to run the lower step again: under the flag that step would write the same file.
#[test]
fn a_lower_file_with_holes_is_not_to_be_made_again() {
    let room = Room::new("holed-below");
    let a = aa(AA_NAT);
    step(&room, "Aa", &["Aa.Nat"], vec![("Aa", a.clone())], &[]);
    let b = vec![(
        "Bb.Top",
        "use Aa.Nat\n\npub b : Type 0\nb = ?\n".to_string(),
    )];
    let at = room.0.join("Bb/Bb.Top.oantt");
    let [holed, _] = [true, false].map(|holes| {
        HOLES.set(holes);
        let handed = vec![("Aa", a.clone()), ("Bb", b.clone())];
        step(&room, "Bb", &["Bb.Top"], handed, &["Aa"]);
        std::fs::read(&at).expect("its file")
    });
    std::fs::write(&at, holed).expect("written");
    let c = vec![("Cc.Top", "use Bb.Top\n".to_string())];
    let handed = vec![("Aa", Vec::new()), ("Bb", b), ("Cc", c)];
    let made = step(&room, "Cc", &["Cc.Top"], handed, &["Bb"]);
    let stopped = made.module("Bb.Top").and_then(|m| m.stopped.as_ref());
    let words = stopped.expect("stopped").words();
    assert!(words.ends_with(crate::artifact::HOLED_FILE), "{words}");
}

/// After runs under `--allow-holes` a step that carries leaves the same files as it does in an empty directory.
#[test]
fn a_step_that_carries_leaves_no_file_with_holes() {
    let (a, head) = (aa(AA_NAT), "from Aa.Nat use N, one\n");
    let mid = "from Bb.Bad use bad, ok\n\npub x : N\nx = bad\n\npub y : N\ny = ok\n";
    for bad in ["?", "Type 0"] {
        let bad = format!("{head}\npub bad : N\nbad = {bad}\n\npub ok : N\nok = one\n");
        let b = vec![("Bb.Bad", bad), ("Bb.Mid", format!("{head}{mid}"))];
        // (each run: whether it allows holes, and whether it carries)
        let left = |before: &[(bool, bool)]| {
            let room = Room::new("after-holes");
            step(&room, "Aa", &["Aa.Nat"], vec![("Aa", a.clone())], &[]);
            for &(holes, carries) in before.iter().chain([&(false, true)]) {
                HOLES.set(holes);
                let handed = vec![("Aa", a.clone()), ("Bb", b.clone())];
                step_as(&room, "Bb", &["Bb.Mid"], handed, &["Aa"], carries);
            }
            let mut all = files(&room.0.join("Bb"));
            all.retain(|(at, _)| at.starts_with("carried") || at.starts_with("Bb.Bad.oantt"));
            all.push((
                "mid".into(),
                std::fs::read(room.0.join("Bb/Bb.Mid.oantt")).expect("its file"),
            ));
            all
        };
        let fresh = left(&[]);
        assert!(left(&[(true, true)]) == fresh);
        assert!(left(&[(false, false), (true, false), (false, false)]) == fresh);
    }
}

/// The file that a run wrote of a module goes while the run is on. What stands above gets no mark for good: the next run takes it.
#[test]
fn a_file_that_goes_under_a_run_leaves_no_mark_above() {
    let at = "from Aa.Top use N, z, s, Path\n";
    let top = vec![("Aa.Top", format!("{HEAD}abbrev pub t : N\nt = z\n"))];
    let texts = |extra: &str| {
        vec![
            (
                "Bb.A",
                format!("{at}\nabbrev pub a : N\na = z\n\nabbrev pub a2 : N\na2 = a\n{extra}"),
            ),
            (
                "Bb.B",
                format!("{at}from Bb.A use a2\n\nabbrev pub b : N\nb = a2\n"),
            ),
            (
                "Bb.C",
                format!("{at}from Bb.B use b\n\npub p : Path N b z\np = λ _. z\n"),
            ),
            (
                "Bb.D",
                format!("{at}from Bb.C use p\n\npub q : Path N z z\nq = p\n"),
            ),
        ]
    };
    let room = Room::new("goes-above");
    let roots = ["Bb.A", "Bb.B", "Bb.C", "Bb.D"];
    step(&room, "Aa", &["Aa.Top"], vec![("Aa", top.clone())], &[]);
    let hand = |b| vec![("Aa", top.clone()), ("Bb", b)];
    step(&room, "Bb", &roots, hand(texts("")), &["Aa"]);
    let edited = texts("\npub extra : N\nextra = z\n");
    GOES.set(Some("Bb.A.oantt"));
    step(&room, "Bb", &roots, hand(edited.clone()), &["Aa"]);
    GOES.set(None);
    let next = step(&room, "Bb", &roots, hand(edited), &["Aa"]);
    let taken = |name| {
        next.module(name)
            .expect("reported")
            .origin
            .taken_from_its_file()
            .is_some()
    };
    assert!(taken("Bb.C") && taken("Bb.D"));
}

/// A step that carries removes a file with holes, and the module is then stopped: no file or marker comes in its place, and the report says that the place has changed.
#[test]
fn a_file_with_holes_that_goes_is_told_where_nothing_comes_in_its_place() {
    let (a, head) = (aa(AA_NAT), "from Aa.Nat use N, one\n");
    let mid = format!("{head}from Bb.Bad use ok\n\npub x : N\nx = ok\n\npub y : N\ny = ?\n");
    let good = format!("{head}\npub ok : N\nok = one\n");
    let broken = format!("{head}\npub ok : N\nok = (\n");
    let lib = |bad: &str| vec![("Bb.Bad", bad.to_string()), ("Bb.Mid", mid.clone())];
    let room = Room::new("goes-told");
    step(&room, "Aa", &["Aa.Nat"], vec![("Aa", a.clone())], &[]);
    HOLES.set(true);
    step(
        &room,
        "Bb",
        &["Bb.Mid"],
        vec![("Aa", a.clone()), ("Bb", lib(&good))],
        &["Aa"],
    );
    HOLES.set(false);
    let made = step(
        &room,
        "Bb",
        &["Bb.Mid"],
        vec![("Aa", a.clone()), ("Bb", lib(&broken))],
        &["Aa"],
    );
    assert!(!room.0.join("Bb/Bb.Mid.oantt").exists());
    assert!(made.module("Bb.Mid").expect("reported").file_written);
}

/// An item to whose module no path leads is written through the part that passes it on, also where the part was still shut when the run came to the module that imports it.
#[test]
fn a_part_that_is_shut_passes_its_names_on_to_the_display() {
    let room = Room::new("passes");
    let one = |name, text: &str| vec![(name, text.to_string())];
    let b =
        "pub use Ff.Top as f\nfrom base.Nat use N, Path\n\npub m : Path N f.x f.x\nm = λ _. f.x\n";
    let deps: [(&str, &[&str]); 4] = [
        ("Aa", &["base"]),
        ("Ff", &["Aa"]),
        ("Bb", &["base", "Ff"]),
        ("Cc", &["base", "Bb", "Ff"]),
    ];
    let a = "from base.Nat use N, z\n\npub x : N\nx = z\n";
    let mut handed = Vec::new();
    for (own, modules, below) in [
        ("Aa", one("Aa.Top", a), &[][..]),
        ("Ff", one("Ff.Top", "pub from Aa.Top use x\n"), &["Aa"]),
        ("Bb", one("Bb.Top", b), &["Aa", "Ff"]),
    ] {
        handed.push((own, modules));
        let made = step_under(&room, own, handed.clone(), &deps[..handed.len()], below);
        assert!(made.accepted(), "{}", brief(&made));
    }
    (handed[0].1, handed[1].1) = (Vec::new(), Vec::new());
    let c = "from Bb.Top use m\n\nbad : Type 0\nbad = m\n";
    handed.push(("Cc", one("Cc.Top", c)));
    AT_THE_TOP.set(true);
    let said = brief(&step_under(&room, "Cc", handed, &deps, &["Bb"]));
    assert!(said.contains("from Ff.Top use x"), "{said}");
}

/// An item of a private child is written through the part that passes it on: its whole name reads only below the parent, here as where the library is whole.
#[test]
fn an_item_of_a_private_child_is_written_through_the_part_that_passes_it_on() {
    let room = Room::new("private-child");
    let hid = "from base.Nat use N, z\n\npub h : N\nh = z\n".to_string();
    let f = "mod Hid\npub from Ff.Top.Hid use h\n".to_string();
    let b =
        "pub use Ff.Top as f\nfrom base.Nat use N, Path\n\npub m : Path N f.h f.h\nm = λ _. f.h\n";
    let deps: [(&str, &[&str]); 3] = [
        ("Ff", &["base"]),
        ("Bb", &["base", "Ff"]),
        ("Cc", &["base", "Bb", "Ff"]),
    ];
    let ff = vec![("Ff.Top", f), ("Ff.Top.Hid", hid)];
    let bb = vec![("Bb.Top", b.to_string())];
    let made = step_under(&room, "Ff", vec![("Ff", ff.clone())], &deps[..1], &[]);
    assert!(made.accepted(), "{}", brief(&made));
    let handed = vec![("Ff", ff), ("Bb", bb.clone())];
    let made = step_under(&room, "Bb", handed, &deps[..2], &["Ff"]);
    assert!(made.accepted(), "{}", brief(&made));
    let c = "from Bb.Top use m\n\nbad : Type 0\nbad = m\n".to_string();
    let handed = vec![("Ff", Vec::new()), ("Bb", bb), ("Cc", vec![("Cc.Top", c)])];
    AT_THE_TOP.set(true);
    let said = brief(&step_under(&room, "Cc", handed, &deps, &["Bb"]));
    assert!(said.contains("from Ff.Top use h"), "{said}");
}

/// So too where parts alone lead to the child, and no path of the check goes through its parent.
#[test]
fn an_item_below_a_private_line_is_not_written_by_its_whole_name() {
    let room = Room::new("private-unwalked");
    let face = with_a_child_to_hide("mod In\npub mod Pass\n");
    let b = over_a_face(&room, "Bb", face.clone(), "pub use Aa.Unstated.Pass as p\n");
    let d = "pub use Bb.Top.p as q\nfrom Aa.Nat use N, Path\n\npub m : Path N q.deep.y q.x\nm = λ _. q.x\n";
    let d = vec![("Dd.Top", d.to_string())];
    let e = vec![("Ee.Top", "bad : Type 0\nbad = Dd.Top.m\n".to_string())];
    let handed = vec![("Aa", face), ("Bb", b), ("Dd", d.clone())];
    let made = step(&room, "Dd", &["Dd.Top"], handed, &["Aa", "Bb"]);
    assert!(made.accepted(), "{}", brief(&made));
    let handed = vec![("Aa", vec![]), ("Bb", vec![]), ("Dd", d), ("Ee", e)];
    let said = brief(&step_as(&room, "Ee", &["Ee.Top"], handed, &["Dd"], false));
    assert!(
        said.contains("from Aa.Unstated.Pass.deep use N, y"),
        "{said}"
    );
    assert!(!said.contains("Unstated.In"), "{said}");
}

/// An item is not written through its own module if that module's part shows nothing, by a path or by a row: it is written through a part that passes it on, or marked as out of reach.
/// And the help on unfolding spells out no `use` line for such a module.
#[test]
fn an_item_is_not_written_through_a_part_that_shows_nothing() {
    let room = Room::new("shows-nothing");
    let aa = vec![
        ("Aa.Nat", format!("{HEAD}unfoldable pub two : N\ntwo = z\n")),
        (
            "Aa.Face",
            "unfoldable pub from Aa.Nat use two\n".to_string(),
        ),
    ];
    let b = "pub use Aa.Face as f\npub from Aa.Nat use z\nfrom Aa.Nat use N, Path, two\n\npub m : Path N two two\nm = λ _. two\n\nabbrev pub Q : Type 0\nQ = Path N two z\n";
    let b = over_a_face(&room, "Bb", aa, b);
    let top = "use Cc.Mid\n\nbad : Type 0\nbad = Bb.Top.m\n\nx : Bb.Top.Q\nx = λ _. Bb.Top.z\n";
    for mid in ["", "pub use Aa.Nat as n\n"] {
        let c = vec![("Cc.Mid", mid.to_string()), ("Cc.Top", top.to_string())];
        let handed = vec![("Aa", Vec::new()), ("Bb", b.clone()), ("Cc", c)];
        let said = brief(&step_as(&room, "Cc", &["Cc.Top"], handed, &["Bb"], false));
        assert!(said.contains("from Aa.Face use two"), "{said}");
        assert!(said.contains("‹out of reach Aa.Nat.N›"), "{said}");
        assert!(said.contains("only an excerpt of that module"), "{said}");
        assert!(
            !said.contains("use Aa.Nat") && !said.contains("from Aa.Nat"),
            "{said}"
        );
    }
}

/// A module that came as a part that shows nothing is shown as nothing, whoever passes it on: its part still joins one that shows the module whole.
#[test]
fn a_part_that_shows_nothing_shows_nothing_when_it_is_passed_on() {
    let mut lib = aa(AA_NAT);
    let shape = "pub from Aa.Nat use N, z\n\nabbrev pub k : N\nk = z\n";
    lib.push(("Aa.Shape", shape.to_string()));
    let item = "from Aa.Shape use N, k\n\nabbrev pub x : N\nx = k\n";
    for (tag, text, shows) in [
        ("nothing-by-a-row", "use Aa.Shape as f\n", None),
        ("nothing-by-an-item", item, None),
        ("nothing-by-the-host", item, Some("Aa.Shape")),
    ] {
        let room = Room::new(tag);
        let d = over_a_face(&room, "Dd", lib.clone(), text);
        let f = vec![("Ff.Top", "pub use Aa.Shape as f\n".to_string())];
        let handed = vec![("Aa", Vec::new()), ("Dd", d.clone()), ("Ff", f.clone())];
        SHOWS.set(shows);
        let made = step(&room, "Ff", &["Ff.Top"], handed, &["Dd"]);
        SHOWS.set(None);
        assert!(made.accepted(), "{tag}: {}", brief(&made));
        assert!(
            matches!(made.carried, Some(Ok(_))),
            "{tag}: {:?}",
            made.carried
        );
        let b = over_a_face(&room, "Bb", lib.clone(), "pub use Aa.Shape as f\n");
        let g = vec![("Gg.Top", "use Ff.Top as a\nuse Bb.Top as b\n".to_string())];
        let handed = vec![
            ("Aa", Vec::new()),
            ("Dd", d),
            ("Ff", f),
            ("Bb", b),
            ("Gg", g),
        ];
        let made = step(&room, "Gg", &["Gg.Top"], handed, &["Ff", "Dd", "Bb"]);
        assert!(made.accepted(), "{tag}: {}", brief(&made));
    }
}

/// Nothing is carried of a library that the host hands to every step.
#[test]
fn a_library_that_every_step_is_handed_is_not_carried() {
    let room = Room::new("everywhere");
    let core = vec![("Core.Nat", AA_NAT.to_string())];
    step(
        &room,
        "Core",
        &["Core.Nat"],
        vec![("Core", core.clone())],
        &[],
    );
    let over = |text: &str| text.replace("Aa.Nat", "Core.Nat");
    let (a, b) = (vec![("Aa.More", over(AA_MORE))], vec![("Bb.Top", over(BB))]);
    let handed = vec![("Core", core.clone()), ("Aa", a.clone())];
    step(&room, "Aa", &["Aa.More"], handed.clone(), &["Core"]);
    let handed = [handed, vec![("Bb", b.clone())]].concat();
    let made = step(&room, "Bb", &["Bb.Top"], handed, &["Core", "Aa"]);
    assert_eq!(made.carried, Some(Ok(vec!["Aa.More".to_string()])));
    let c = vec![("Cc.Top", CC.to_string())];
    let handed = vec![("Core", core), ("Aa", Vec::new()), ("Bb", b), ("Cc", c)];
    let made = step(&room, "Cc", &["Cc.Top"], handed, &["Core", "Bb"]);
    assert!(made.accepted(), "{}", brief(&made));
}

/// A file that found a name in a part's table is held to it where the library is whole.
#[test]
fn a_name_that_a_part_showed_is_held_where_the_library_is_whole() {
    let room = Room::new("shown-then-whole");
    let face = |of: &str| -> Library {
        let (mut all, line) = (with_a_face(""), format!("pub from Aa.More use {of} as r\n"));
        all[2].1.insert_str(0, &line);
        all
    };
    let b = over_a_face(&room, "Bb", face("two"), "pub use Aa.Face as f\n");
    let c = "pub x : Bb.Top.f.N\nx = Bb.Top.f.r\n".to_string();
    let c = vec![("Cc.Top", c)];
    let handed = vec![("Aa", Vec::new()), ("Bb", b.clone()), ("Cc", c.clone())];
    assert!(step(&room, "Cc", &["Cc.Top"], handed, &["Bb"]).accepted());
    for (of, taken) in [("two", true), ("idle", false)] {
        over_a_face(&room, "Bb", face(of), "pub use Aa.Face as f\n");
        let d = vec![("Dd.Top", "from Cc.Top use x\n".to_string())];
        let all = [("Aa", face(of)), ("Bb", b.clone()), ("Cc", c.clone())];
        let handed = [all.to_vec(), vec![("Dd", d)]].concat();
        let _ = std::fs::remove_dir_all(room.0.join("Dd"));
        let made = step_as(&room, "Dd", &["Dd.Top"], handed, &["Aa", "Bb", "Cc"], false);
        let from_its_file = made
            .module("Cc.Top")
            .expect("reported")
            .origin
            .taken_from_its_file();
        assert_eq!(from_its_file.is_some(), taken, "{of}: {}", brief(&made));
    }
}

/// So where a job holds the file's reads ahead of its turn.
#[test]
fn so_where_a_job_holds_the_reads() {
    DRAWS.set(Some(7));
    a_name_that_a_part_showed_is_held_where_the_library_is_whole();
    DRAWS.set(None);
}

#[test]
fn a_refusal_that_stops_the_statements_is_named() {
    let room = Room::new("refusal-named");
    let (twice, end) = ("dbl (".repeat(16), ")".repeat(16));
    let low = &format!(
        "from Aa.Nat use N, z, s, Path\n\npub q : N\nq = z\n\nabbrev dbl : N → N\ndbl z = z\ndbl (s n) = s (s (dbl n))\n\nabbrev none : N → N\nnone z = z\nnone (s n) = none n\n\ndear : Path N (none ({twice}s z{end})) z\ndear = λ _. z\n"
    );
    let top = "pub from Aa.Nat use N\nfrom Aa.Low use q\n\npub g : N\ng = q\n";
    let aa = [("Aa.Nat", HEAD), ("Aa.Low", low), ("Aa.Top", top)];
    let aa: Library = aa.map(|(name, text)| (name, text.to_string())).into();
    SHOWS.set(Some("Aa.Top"));
    STATEMENTS_ALONE.set(true);
    STEPS_NOW.set(Some(40_000));
    let made = step(&room, "Aa", &["Aa.Low", "Aa.Top"], vec![("Aa", aa)], &[]);
    STEPS_NOW.set(None);
    STATEMENTS_ALONE.set(false);
    SHOWS.set(None);
    let said = (made.carried.expect("it carries").err()).unwrap_or_default();
    assert!(said.contains("Aa.Low: `dear` was not admitted: "), "{said}");
}

/// A shut body comes to cite a module more, which stands higher than all that it cited. The head of its part does not move, and no part comes or goes.
#[test]
fn a_parts_head_goes_by_what_is_carried() {
    let heads = |body: &str| {
        let room = Room::new("still-heads");
        let mut a = aa(AA_NAT);
        a.push((
            "Aa.Shut",
            format!("from Aa.Nat use N\n\npub f : N\nf = {body}\n"),
        ));
        over_a_face(
            &room,
            "Bb",
            a,
            "from Aa.Nat use N\nfrom Aa.Shut use f\n\npub g : N\ng = f\n\nabbrev pub h : N\nh = f\n",
        );
        let parts = files(&room.0.join("Bb").join("carried")).into_iter();
        let parts = parts.filter(|(file, _)| file.extension().is_some_and(|it| it == "oantt"));
        let lines = |bytes: Vec<u8>| -> Vec<String> {
            let text = String::from_utf8_lossy(&bytes).into_owned();
            let head = text
                .lines()
                .take_while(|line| !line.starts_with("--@ head"));
            let said = head.filter(|line| !line.starts_with("--@ seal"));
            said.map(str::to_string).collect()
        };
        parts
            .map(|(file, bytes)| (file, lines(bytes)))
            .collect::<Vec<_>>()
    };
    assert_eq!(heads("Aa.Nat.one"), heads("Aa.More.two"));
}

/// A file that went through the whole table of a shown part serves a step above that has the module whole and a library beneath it as parts, where it cannot be made again. It is held to each
/// name that the part showed, and to those of a part that a row leads into.
#[test]
fn a_file_that_went_through_a_parts_table_serves_a_step_that_has_the_module_whole() {
    let room = Room::new("walked");
    // `data`: the name that is a data type in this state of the library
    let mid = |data: &str| {
        let item = |x: &str| match x == data {
            true => format!("pub data {x} : Type 0 where\n"),
            false => format!("abbrev pub {x} : N\n{x} = one\n"),
        };
        let uses = "from Aa.Nat use N, one\n";
        let text = format!(
            "{uses}pub use Ab.Low as low\n\nabbrev pub T : Type 0\nT = N\n\nabbrev pub x : T\nx = one\n\n{}",
            item("y")
        );
        let low = format!("{uses}\n{}", item("w"));
        ("Ab", vec![("Ab.Mid", text), ("Ab.Low", low)])
    };
    let one = |root: &'static str, text: &str| {
        let top: &'static str = format!("{root}.Top").leak();
        (root, vec![(top, text.to_string())])
    };
    let (b, c, d) = (
        one("Bb", "pub use Ab.Mid as mid\n"),
        one("Cc", "filled: walks : Ab.Mid.T = Ab.Mid.x"),
        one("Dd", "from Cc.Top use walks\nfrom Ab.Mid use y\n"),
    );
    let told = |handed: Vec<(&'static str, Library)>, below: &[&str]| {
        let (own, top) = handed.last().map(|it| (it.0, it.1[0].0)).expect("its own");
        brief(&step(&room, own, &[top], handed, below))
    };
    let (a, none) = (|| ("Aa", aa(AA_NAT)), |root| (root, Vec::new()));
    assert_eq!(told(vec![a()], &[]), "");
    assert_eq!(told(vec![a(), mid("")], &["Aa"]), "");
    assert_eq!(told(vec![none("Aa"), mid(""), b.clone()], &["Ab"]), "");
    assert_eq!(
        told(vec![none("Aa"), none("Ab"), b, c.clone()], &["Bb"]),
        ""
    );
    let top = |data| {
        let handed = vec![none("Aa"), mid(data), none("Bb"), c.clone(), d.clone()];
        told(handed, &["Ab", "Cc"])
    };
    assert_eq!(top(""), "");
    // (in another state of the library a name that a part showed says something else)
    for data in ["y", "w"] {
        assert_eq!(told(vec![a(), mid(data)], &["Aa"]), "");
        let said = top(data);
        assert!(said.contains(&format!("say of `{data}`")), "{said}");
    }
}

/// A check that writes statements alone writes the bytes that a second check cuts from its files, from nothing and over its own files.
#[test]
fn statements_that_a_check_writes_itself_are_those_that_a_second_check_cuts() {
    let more = "\naxiom pub given : N\n\nhelper : N\nhelper = given\n\npub over : N\nover = helper\n\npub bad : N\nbad = N\n\npub data D : Type 0 where\n  d : bad bad → D\n\npub record R : Type 0 where\n  pub r : one\n";
    let (room, face) = (Room::new("statements"), with_a_face(more));
    let both = |own: &'static str,
                module: &'static str,
                handed: Vec<(&'static str, Library)>,
                below: &[&str]| {
        let texts = &handed.last().expect("its own").1;
        let _ = std::fs::remove_dir_all(room.0.join(own));
        let roots: Vec<&str> = texts.iter().map(|(name, _)| *name).collect();
        let written = || {
            SHOWS.set(Some(module));
            STATEMENTS_ALONE.set(true);
            let made = step(&room, own, &roots, handed.clone(), below);
            STATEMENTS_ALONE.set(false);
            SHOWS.set(None);
            assert!(room.0.join(own).join(format!("{module}.oantt")).exists());
            // (what is not shown, and that nothing shown mentions, stays shut)
            if let Some(proof) = made.module("Bb.Proof") {
                use crate::session::CheckedFile::{Held, NotFound};
                let shut = matches!(proof.checked_file, Held(it) if it.unopened());
                assert!(shut || proof.checked_file == NotFound);
            }
            (made.carried, files(&room.0.join(own).join("carried")))
        };
        let (cold, warm) = (written(), written());
        step(&room, own, &roots, handed.clone(), below);
        SHOWS.set(Some(module));
        let cut = step(
            &room,
            "Cut",
            &[module],
            handed.clone(),
            &[&[own], below].concat(),
        );
        SHOWS.set(None);
        assert!(matches!(&cut.carried, Some(Ok(parts)) if !parts.is_empty()));
        let cut = (cut.carried, files(&room.0.join("Cut/carried")));
        assert!(cold == cut && warm == cut, "{:?} {:?}", cold.0, cut.0);
    };
    both("Aa", "Aa.Face", vec![("Aa", face.clone())], &[]);
    let top = "pub use Aa.Face as f\nfrom Bb.Low use low\n\nabbrev pub x : f.N\nx = low\n\npub y : f.N\ny = f.over\n";
    let low = "from Aa.Face use N, over\n\npub low : N\nlow = over\n\npub idle : N\nidle = low\n";
    let proof = "from Bb.Top use x\nfrom Aa.Face use N\n\npub p : N\np = x\n";
    let b = [("Bb.Top", top), ("Bb.Low", low), ("Bb.Proof", proof)];
    let b = Vec::from(b.map(|(name, text)| (name, text.to_string())));
    both("Bb", "Bb.Top", vec![("Aa", face), ("Bb", b)], &["Aa"]);
}

/// `Aa.Extra` is shown while it passes. Once a declaration is refused at a limit the statements go without it, and nothing above can name it. It stops them if a shown module lies above or below it, or passes it on.
#[test]
fn a_module_that_is_shown_if_filed_is_left_out_at_a_limit() {
    let (twice, end) = ("dbl (".repeat(16), ")".repeat(16));
    let extra = format!(
        "from Aa.Nat use N, z, s, Path\n\npub q : N\nq = z\n\nabbrev dbl : N → N\ndbl z = z\ndbl (s n) = s (s (dbl n))\n\nabbrev none : N → N\nnone z = z\nnone (s n) = none n\n\ndear : Path N (none ({twice}s z{end})) z\ndear = λ _. z\n"
    );
    for limit in [None, Some(40_000)] {
        let room = Room::new("if-filed");
        let aa = vec![("Aa.Nat", HEAD.to_string()), ("Aa.Extra", extra.clone())];
        SHOWS.set(Some("Aa.Nat"));
        SHOWS_IF_FILED.set(Some("Aa.Extra"));
        STATEMENTS_ALONE.set(true);
        STEPS_NOW.set(limit);
        let made = step(&room, "Aa", &["Aa.Nat", "Aa.Extra"], vec![("Aa", aa)], &[]);
        STATEMENTS_ALONE.set(false);
        SHOWS_IF_FILED.set(None);
        SHOWS.set(None);
        assert!(matches!(made.carried, Some(Ok(_))), "{:?}", made.carried);
        let above = |body: &str| {
            let cc = format!("from Aa.Nat use N\n\npub x : N\nx = {body}\n");
            let handed = vec![("Aa", Vec::new()), ("Cc", vec![("Cc.Top", cc)])];
            step_as(&room, "Cc", &["Cc.Top"], handed, &["Aa"], false).accepted()
        };
        let named = [above("Aa.Nat.z"), above("Aa.Extra.q")];
        STEPS_NOW.set(None);
        assert_eq!(named, [true, limit.is_none()]);
    }
    let (face, kid) = ("pub use Aa.Extra as e\n", "pub k : Type 1\nk = Type 0\n");
    for (shows, if_filed, more) in [
        ("Aa.Nat", "Aa.Nat.Extra", None),
        ("Aa.Face", "Aa.Extra", Some(face)),
        ("Aa.Extra.Kid", "Aa.Extra", Some(kid)),
    ] {
        let room = Room::new("if-filed-needed");
        let mut aa = vec![("Aa.Nat", HEAD.to_string()), (if_filed, extra.clone())];
        aa.extend(more.map(|text| (shows, text.to_string())));
        SHOWS.set(Some(shows));
        SHOWS_IF_FILED.set(Some(if_filed));
        STATEMENTS_ALONE.set(true);
        STEPS_NOW.set(Some(40_000));
        let made = step(&room, "Aa", &[shows, if_filed], vec![("Aa", aa)], &[]);
        STEPS_NOW.set(None);
        STATEMENTS_ALONE.set(false);
        SHOWS_IF_FILED.set(None);
        SHOWS.set(None);
        let stops = matches!(&made.carried, Some(Err(why)) if why.contains(if_filed));
        assert!(stops, "{shows}: {:?}", made.carried);
    }
}

/// No statements are written over a module whose file cannot be written. One that goes afterward hides nothing, and a module beside them needs no file.
#[test]
fn a_module_with_no_file_stops_the_statements() {
    let low = "from Aa.Nat use N, z\n\npub q : N\nq = z\n";
    let top = "pub from Aa.Nat use N\nfrom Aa.Low use q\n\npub g : N\ng = q\n";
    for (top, goes, planted, why) in [
        (top, Some("Aa.Low.oantt"), None, ""),
        (
            top,
            None,
            Some("Aa/Aa.Low.oantt"),
            "no part of module Aa.Top can be written: no checked file could be written for module Aa.Low: ",
        ),
        ("pub from Aa.Nat use N\n", None, Some("Aa/Aa.Low.oantt"), ""),
    ] {
        let room = Room::new("no-statements");
        if let Some(folder) = planted {
            std::fs::create_dir_all(room.0.join(folder)).expect("a folder");
        }
        let aa = [("Aa.Nat", HEAD), ("Aa.Low", low), ("Aa.Top", top)];
        let aa: Library = aa.map(|(name, text)| (name, text.to_string())).into();
        SHOWS.set(Some("Aa.Top"));
        STATEMENTS_ALONE.set(true);
        GOES.set(goes);
        let made = step(&room, "Aa", &["Aa.Low", "Aa.Top"], vec![("Aa", aa)], &[]);
        let said = (made.carried.expect("it carries").err()).unwrap_or_default();
        assert!(
            said.contains(why) && said.is_empty() == why.is_empty(),
            "{why}: {said}"
        );
    }
    SHOWS.set(None);
    STATEMENTS_ALONE.set(false);
}

const LACKS: &str = "asked-of-a-part-that-lacks-names";

/// The code of what stopped `Cc.Top`.
fn stopped_by(c: &LibraryChecked) -> Option<&'static str> {
    let stopped = c.module("Cc.Top").expect("reported").stopped.as_ref();
    stopped.map(|e| e.message.matter().expect("a finding").code())
}

/// A plug-in goes by whether a module has a name. One check of all refuses what rests on "no", so the step that asks a part which shows nothing is stopped.
/// `Ab.Mid` has `late`. Nothing passes it on, so its part shows no name. The plug-in takes `late` where it finds it, and `Bb.Top.y` where not, by the name and through the table.
#[test]
fn a_module_whose_plugin_probes_a_part_that_shows_no_names_is_stopped() {
    let nat = || ("Aa", aa(AA_NAT));
    let mid =
        "from Aa.Nat use N, one, z\n\nabbrev pub x : N\nx = one\n\nabbrev pub late : N\nlate = z\n";
    let mid = || ("Ab", vec![("Ab.Mid", mid.to_string())]);
    let own = |root: &'static str, text: String| -> (&'static str, Library) {
        (
            root,
            vec![(format!("{root}.Top").leak() as &'static str, text)],
        )
    };
    let b = own(
        "Bb",
