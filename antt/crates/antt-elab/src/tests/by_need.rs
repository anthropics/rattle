// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! LOADING BY NEED (`crate::by_need`): a check whose caller wants nothing of the session afterward loads, of a cached module that it opens, the data
//! declarations, the records and the definitions that are asked for. What such a run says and writes is what a run says and writes that loads every module whole. Each text here
//! is run both ways, over copies of one cache. (Over some sixty kinds of edit of a whole library: `tests/filled.rs`, whose runs that leave files unopened load by need; there
//! all that was left out enters at the end, and the kernel and the table are held to a whole load's.)

use super::axioms::{Room, over, run_over};
use super::filled::{files, said};
use crate::session::{CheckOptions, LibraryChecked, ModuleOrigin};

/// The definitions that the kernel holds, by name.
fn definitions(c: &LibraryChecked) -> Vec<String> {
    (c.globals.defs().iter().flatten())
        .map(|d| d.name.to_string())
        .collect()
}

fn holds(c: &LibraryChecked, name: &str) -> bool {
    definitions(c).iter().any(|d| d == name)
}

/// `before` is checked into a cache. Then `after` is checked over a copy of the cache by need, and over another with every module loaded whole. The two say the same and
/// leave the same files. The run by need is handed back, then the whole one.
fn both_ways(
    tag: &str,
    before: &[(&str, &str)],
    after: &[(&str, &str)],
    roots: &[&str],
) -> (LibraryChecked, LibraryChecked) {
    let room = Room::new(&format!("by-need-{tag}"));
    let [filled, lean, full] = ["filled", "lean", "full"].map(|dir| room.0.join(dir));
    let cold = run_over(before, roots, over(filled.clone(), true));
    let refused = |line: &String| line.contains("Rejected") || !line.contains("stopped None");
    assert!(
        !said(&cold).iter().any(refused),
        "PREMISE: {:#?}",
        said(&cold)
    );
    super::edits::copy_dir(&filled, &lean);
    super::edits::copy_dir(&filled, &full);
    let by_need = run_over(after, roots, over(lean.clone(), false));
    let whole = run_over(after, roots, over(full.clone(), true));
    assert_eq!(said(&by_need), said(&whole));
    assert!(files(&lean) == files(&full), "the two leave other files");
    (by_need, whole)
}

const A: &str = "pub data N : Type 0 where\n  z : N\n  s : N → N\n\nabbrev pub x : N\nx = z\n\nabbrev pub y : N\ny = s x\n\nabbrev pub lone : N\nlone = s z\n";

/// Of a module that is opened, what is asked for enters with what it mentions, and the rest stays out. The data declaration is in from the opening.
#[test]
fn what_nobody_asks_for_stays_out() {
    let b = "from A use N, y, lone\n\nabbrev pub b : N\nb = y\n";
    let edited = format!("{b}\nabbrev pub c : N\nc = b\n");
    let (before, after) = ([("A", A), ("B", b)], [("A", A), ("B", &*edited)]);
    let (by_need, whole) = both_ways("stays-out", &before, &after, &["A", "B"]);
    assert!(by_need.first_attempt.is_none() && by_need.accepted());
    for (name, there) in [("A.y", true), ("A.x", true), ("A.lone", false)] {
        assert_eq!(holds(&by_need, name), there, "{name}");
        assert!(holds(&whole, name), "{name}");
    }
    assert!(by_need.globals.lookup_data("A.N").is_some());
}

/// A tactic that ends for want of hypotheses has missed no body, so the check doesn't start over.
#[test]
fn a_call_that_wants_hypotheses_has_missed_no_body() {
    let b = "from A use N, z, s\n\nabbrev T : N → Type 0\nT _ = let M = N in M\n\nabbrev keep : {X Y : Type 0} → X → Y → X\nkeep a b = a\n\n\
        record D (X : Type 0) : Type 0 where\n  value : X\n\ninstance abbrev dn : D N\ndn = record { value = z }\n\n\
        abbrev dflt : {X : Type 0} ⦃d : D X⦄ → X\ndflt ⦃d⦄ = d.value\n\nabbrev l : N → Path (Type 0) N N\nl _ = λ _. N\n";
    let v =
        "\nv : N × T z\nv = let b = z in let w = dflt in rw l (keep (z, z) (let q : N = w in q))\n";
    let (before, after) = ([("A", A), ("B", b)], [("A", A), ("B", &*format!("{b}{v}"))]);
    let (by_need, _) = both_ways("wants", &before, &after, &["B"]);
    assert!(by_need.first_attempt.is_none());
    assert!(said(&by_need).concat().contains("RewriteUndetermined"));
}

/// A module with named blocks, or with a row for another's, is opened when it is needed, like any other.
#[test]
fn a_module_with_named_blocks_is_opened_by_need() {
    let a = "pub mod X where\n  pub data T : Type 0 where\n";
    let (b, c) = ("pub use A.X\n", "use B\n\npub c : Type 0\nc = B.X.T\n");
    for (d, opens) in [("from C use c\n", false), ("d : Type 0\nd = B.X.T\n", true)] {
        let before = [("A", a), ("B", b), ("C", c), ("D", "")];
        let after = [("A", a), ("B", b), ("C", c), ("D", d)];
        let (by_need, _) = both_ways("blocks", &before, &after, &["C", "D"]);
        assert!(by_need.first_attempt.is_none() && by_need.accepted());
        assert_eq!(unopened(&by_need).contains(&"A"), !opens, "{d}");
    }
}

/// A name that a module passes on opens its own module alone, also where the text is refused or has a hole. A qualifier wants all names. No check starts over.
#[test]
fn a_name_that_is_passed_on_opens_its_own_module() {
    let one = |name: &str| {
        format!(
            "pub data {name}T : Type 0 where\n\nunfoldable pub {name} : Type 0\n{name} = Unit {{0}}\n\npub record {name}-r : Type 0 where\n  pub v : Unit {{0}}\n"
        )
    };
    let (a, b) = (one("a"), one("b"));
    let face = "pub from A use a, a-r\nunfoldable pub from B use b\npub from B use b-r as a-w\n\npub mod In where\n  pub from B use bT\n";
    for (k, (text, opens_b)) in [
        ("from F use a\n\nx : Type 0\nx = a\n", false),
        ("from F use a-r\n\nx : a-r → Unit {0}\nx = a-r.v\n", false),
        ("x : Type 0\nx = F.a\n", false),
        ("from F use a, aa\n", false),
        ("from F use a\n\nx : a\nx = nope\n", false),
        ("pub from F use a\n\npub ruleset r = (a)\n", false),
        ("from F.In use bT\n\nx : Type 0\nx = bT\n", true),
        ("use F\n\nx : Type 0\nx = F.a\n", true),
        ("from F use b\n\nx : b\nx = tt\n", true),
        ("from F use a\n\nx : Type 0\nx = a.w\n", false),
    ]
    .into_iter()
    .enumerate()
    {
        let before = [("A", &*a), ("B", &*b), ("F", face), ("U", "")];
        let after = [("A", &*a), ("B", &*b), ("F", face), ("U", text)];
        let (by_need, _) = both_ways(&format!("passed-on-{k}"), &before, &after, &["F", "U"]);
        let opened = by_need.globals.lookup_data("B.bT").is_some();
        let started_over = by_need.first_attempt.is_some();
        assert_eq!((opened, started_over), (opens_b, false), "{text}");
    }
}

/// The members of a cached set are looked up when a text takes the set, and not when it names something else of the set's module. No check starts over.
#[test]
fn a_sets_members_wait_until_a_text_takes_the_set() {
    let c = "pub record C (A : Type 0) : Type 0 where\n  pub v : A\n\nabbrev pub get : {A : Type 0} → ⦃c : C A⦄ → A\nget ⦃c⦄ = c.v\n";
    let one = |x: &str| {
        format!(
            "from C use C\n\npub data {x}T : Type 0 where\n  {x}t : {x}T\n\ninstance abbrev pub {x} : C {x}T\n{x} = record {{ v = {x}t }}\n\npub {x}-same : (u : {x}T) → Path {x}T u u\n{x}-same u = λ i. u\n"
        )
    };
    let (a, b) = (one("a"), one("b"));
    let low = "from B use b, b-same\n\npub instances bs = (b)\n\npub ruleset br = (b-same)\n";
    let sets = "from A use a, a-same\nfrom L use bs, br\n\npub instances all = (a, bs)\n\npub ruleset rules = (← a-same, br)\n\nabbrev pub k : Type 0\nk = Unit {0}\n";
    let by = |how: &str| format!("x : (u : A.aT) → Path A.aT u u\nx u = {how}\n");
    for (k, (text, opens_b)) in [
        ("from S use k\n\nx : k\nx = tt\n".to_string(), false),
        ("pub from S use rules\n".into(), false),
        ("from S use k\n\nx : k\nx = nope\n".into(), false),
        (
            "from S use all\nfrom C use get\n\nx : A.aT\nx = get\n".into(),
            true,
        ),
        (
            "mod In where\n  from S use all\n  x : A.aT\n  x = C.get\n".into(),
            true,
        ),
        ("x : A.aT\nx = C.get\n".into(), false),
        (
            "from S use rules\n\npub ruleset mine = (rules)\n".into(),
            true,
        ),
        (
            format!("from S use rules\n\n{}", by("simp rules (λ i. u)")),
            true,
        ),
        (by("simp S.rules (λ i. u)"), true),
        (by("simp S.all (λ i. u)"), true),
    ]
    .into_iter()
    .enumerate()
    {
        let below = [("C", c), ("A", &*a), ("B", &*b), ("L", low), ("S", sets)];
        let with = |text| Vec::from_iter(below.into_iter().chain([("U", text)]));
        let (by_need, _) = both_ways(&format!("set-{k}"), &with(""), &with(&text), &["S", "U"]);
        let opened = by_need.globals.lookup_data("B.bT").is_some();
        let started_over = by_need.first_attempt.is_some();
        assert_eq!((opened, started_over), (opens_b, false), "{text}");
    }
}

/// A file that is checked by its path loads its imports by need too. It is made from the text that was given, though its checked file holds, and the cache keeps that file. It is told what it is told with all
/// loaded, also where it does not parse, closes a cycle, or has a path behind a refusal.
#[test]
fn a_file_that_is_checked_by_its_path_loads_by_need() {
    let b = "from l.A use N, y\n\nabbrev pub b : N\nb = y\n";
    let project = r#"{"name": "l"}"#;
    let texts = [
        ("antt-project.json", project),
        ("src/A.antt", A),
        ("src/B.antt", b),
        ("src/C.antt", "pub k : l.A.N\nk = l.B.b\n"),
        ("src/D.antt", "pub k : Type 0\nk = Type 0\n"),
    ];
    let tree = super::modules::Tree::new("by-need-a-file", &texts);
    let (at, dir) = (tree.path("src/B.antt"), tree.path("cache"));
    let project = crate::project::Project::read(&tree.path("antt-project.json")).unwrap();
    antt_terms::with_large_stack(move |stack| {
        let opts = |session_wanted| CheckOptions {
            cache: Some(crate::session::Cache {
                dir: dir.clone(),
                threads: 0,
            }),
            session_wanted,
            ..CheckOptions::on(stack)
        };
        crate::session::check_library(&project, 0, opts(false)).expect("it is read");
        let kept = || ["l.B.oantt", "judged"].map(|it| std::fs::read(dir.join(it)).unwrap());
        let before = kept();
        for (more, by_need) in [
            ("", true),
            ("c : N\nc = ?\n\nd : N\nd = N\n", true),
            ("c : l.D.k\nc = (\n", false),
            ("c : N\nc = l.C.k\n", false),
            ("c : Nope\nc = l.D.k\n", true),
        ] {
            let text = format!("{b}{}{more}", if more.is_empty() { "" } else { "\n" });
            let [lean, whole] =
                [false, true].map(|it| crate::session::check_path(&at, &text, opts(it)));
            let said = |c: &crate::session::Checked| {
                let of = |d: &crate::session::DeclReport| {
                    let errors = Vec::from_iter(d.errors.iter().map(|e| e.words().into_owned()));
                    (d.name.clone(), d.status, d.goals.len(), errors)
                };
                let amiss =
                    (c.modules.iter().flat_map(|m| &m.decls)).filter(|d| !d.errors.is_empty());
                let all = Vec::from_iter(amiss.chain(&c.decls).map(of));
                (c.verdict(), c.stopped.is_some(), c.modules.len(), all)
            };
            assert_eq!(said(&lean), said(&whole));
            let lone = |c: &crate::session::Checked| c.globals.lookup("l.A.lone").is_some();
            assert_eq!(lone(&lean) != lone(&whole), by_need, "{more}");
            assert!(before == kept(), "{more}");
        }
    });
}

/// A checked file is held to each symbol that a long `unfolding` line opens, whether its groups were elaborated or taken from their records.
#[test]
fn a_file_reads_what_a_long_line_opens_one_by_one() {
    let low = |line: &str| {
        let many = String::from_iter((1..70).map(|k| format!("f{k} : N\nf{k} = z\n\n")));
        let names = String::from_iter((0..70).map(|k| format!(" f{k}")));
        format!(
            "from A use N, z\n\npub g : N\ng = z\n\nf0 : N\n{line}f0 = z\n\n{many}unfoldable pub all : N\nunfolding{names}\nall = z\n"
        )
    };
    let (opens, shut) = (low("unfolding g\n"), low(""));
    let top = "from A use N, z\nfrom L use g, all\n\nu : Id N g z\nunfolding all\nu = refl\n";
    for from_records in [false, true] {
        let room = Room::new(&format!("long-line-{from_records}"));
        let run = |low: &str, top: &str| {
            let texts = [("A", A), ("L", low), ("T", top)];
            run_over(&texts, &["T"], over(room.0.join("c"), false))
        };
        assert!(run(&opens, top).accepted());
        let top = format!(
            "{top}{}",
            if from_records { "\nv : N\nv = z\n" } else { "" }
        );
        let again = run(&opens, &top);
        let reused = (again.module("T").expect("T").decls.iter()).any(|d| d.reused);
        assert!(again.accepted() && reused == from_records);
        assert!(!run(&shut, &top).accepted(), "{from_records}");
    }
}

/// What lists the arguments of a `use` line is there when a print reads it, and a module that is passed on at arguments can be opened after the module that it denotes.
#[test]
fn applied_modules_are_loaded_by_need() {
    let m = "from A use N\nmod M (n : N) where\n\npub data T : Type 0 where\n  t : T\n";
    let g = "from A use N, x, z\n\npub h : (M.T x → N) → N\nh f = z\n";
    let below = [
        ("A", A),
        ("M", m),
        ("G", g),
        ("F", "pub from M A.x use T\n"),
        ("Kid", "pub use M A.x as Q\n"),
        ("P", "pub use Kid.Q\n"),
    ];
    for (top, more) in [
        (
            "from A use N\nfrom G use h\nfrom F use T\n",
            "b : N\nb = h N\n",
        ),
        (
            "from A use N\nfrom G use h\nuse F as Q\n",
            "b : N\nb = h N\n",
        ),
        ("use P\n", "b : P.Q.T\nb = P.Q.t\n"),
    ] {
        let edited = format!("{top}\n{more}");
        let with = |top| Vec::from_iter(below.into_iter().chain([("B", top)]));
        let (by_need, _) = both_ways("applied", &with(top), &with(&edited), &["B"]);
        assert!(by_need.first_attempt.is_none(), "{edited}");
    }
}

/// A module that passes on a name whose argument was refused is checked again when the argument comes to rest on an axiom.
#[test]
fn an_argument_that_comes_to_be_admitted_is_seen_by_who_passes_the_name_on() {
    let room = Room::new("argument-admitted");
    let rests_on = |h: &str| {
        let x = format!("from A use N\n\naxiom pub ax : N\n\npub h : N\nh = {h}\n");
        let m = "from A use N\nmod M (n : N) where\n\npub c : N\nc = n\n";
        let (f, top) = ("pub from M X.h use c\n", "pub from F use c\n");
        let texts = [("A", A), ("X", &*x), ("M", m), ("F", f), ("Top", top)];
        let c = run_over(&texts, &["Top"], over(room.0.clone(), false));
        c.module("Top").expect("reported").rests_on.len()
    };
    assert_eq!(["N", "ax"].map(rests_on), [0, 1]);
}

/// An axiom that nobody asks for is reported all the same, and has no view of the kernel's. (Asking for the views does not panic.)
#[test]
fn an_axiom_that_stays_out_has_no_view() {
    let a = format!("{A}\naxiom pub given : N\n");
    let b = "from A use N, y\n\nabbrev pub b : N\nb = y\n";
    let edited = format!("{b}\nabbrev pub c : N\nc = b\n");
    let (before, after) = ([("A", &*a), ("B", b)], [("A", &*a), ("B", &*edited)]);
    let (by_need, whole) = both_ways("no-view", &before, &after, &["A", "B"]);
    for (c, held) in [(&by_need, false), (&whole, true)] {
        let at = c.modules.iter().position(|m| m.name == "A").expect("A");
        let views = crate::report::library_kernel_views(c).swap_remove(at);
        let there: Vec<bool> = views.iter().map(Option::is_some).collect();
        assert_eq!(there, [held]);
    }
}

/// A module's checked file that a run by need writes has every read of what entered while the module was elaborated, between two of its groups too. So it falls when that changes.
/// (An item that enters late lies among the ids of the module in hand. Taken for the module's own, it would be left out of the reads.)
#[test]
fn what_enters_between_two_groups_is_read() {
    let m = "from A use N, z, s, x, lone\n\nabbrev pub first : N\nfirst = x\n\nabbrev pub second : Id N lone (s z)\nsecond = refl\n";
    let room = Room::new("by-need-between");
    let [lean, full] = ["lean", "full"].map(|dir| room.0.join(dir));
    for (dir, wanted) in [(&lean, false), (&full, true)] {
        assert!(run_over(&[("A", A)], &["A"], over(dir.clone(), wanted)).accepted());
        // (`A` is taken from its file, and `M` is elaborated over it)
        let c = run_over(
            &[("A", A), ("M", m)],
            &["A", "M"],
            over(dir.clone(), wanted),
        );
        assert!(c.accepted() && c.first_attempt.is_none());
        assert_eq!(holds(&c, "A.y"), wanted);
    }
    assert!(files(&lean) == files(&full), "the two leave other files");
    let other = A.replace("lone = s z", "lone = z");
    for (dir, wanted) in [(&lean, false), (&full, true)] {
        let c = run_over(
            &[("A", &other), ("M", m)],
            &["A", "M"],
            over(dir.clone(), wanted),
        );
        let of_m = c.modules.iter().find(|m| m.name == "M").expect("reported");
        assert!(
            !matches!(of_m.origin, ModuleOrigin::Artifact { .. }),
            "session wanted: {wanted}: {:?}",
            of_m.origin
        );
    }
    assert!(files(&lean) == files(&full), "the two leave other files");
}

/// The axioms that a declaration rests on are listed in the order of their module's text, whichever was asked for first.
#[test]
fn axioms_are_listed_in_the_order_of_their_text() {
    let low = "pub data Two : Type 0 where\n  ff : Two\n  tt : Two\n\naxiom pub p : Two\n\naxiom pub q : Two\n\npub pick : Two → Two → Two\npick a b = a\n";
    let top = "from Low use Two, p, q, pick\n\npub late : Two\nlate = q\n\npub early : Two\nearly = p\n\npub both : Two\nboth = pick late early\n";
    let edited = format!("{top}-- edited\n");
    let (before, after) = (
        [("Low", low), ("Top", top)],
        [("Low", low), ("Top", &*edited)],
    );
    let (by_need, whole) = both_ways("axioms", &before, &after, &["Low", "Top"]);
    for c in [&by_need, &whole] {
        let of_top = c
            .modules
            .iter()
            .find(|m| m.name == "Top")
            .expect("reported");
        let both = of_top
            .decls
            .iter()
            .find(|d| d.name == "both")
            .expect("reported");
        assert_eq!(both.depends_on_axioms, ["Low.p", "Low.q"]);
    }
    assert!(by_need.first_attempt.is_none());
}

/// Whether a name is taken is answered for what has not entered as for what has: the question is a read of the group's, and its answer is saved.
#[test]
fn a_name_is_taken_by_what_has_not_entered() {
    let b = "from A use N, x\n\nabbrev pub b : N\nb = x\n";
    let edited = format!("{b}-- edited\n");
    let (before, after) = ([("A", A), ("B", b)], [("A", A), ("B", &*edited)]);
    let (by_need, _) = both_ways("name-taken", &before, &after, &["A", "B"]);
    assert!(!holds(&by_need, "A.lone"));
    let (table, globals) = (&by_need.table, &by_need.globals);
    assert!(table.name_taken(globals, "A.lone") && table.name_taken(globals, "A.x"));
    assert!(!table.name_taken(globals, "A.none") && !table.name_taken(globals, "lone"));
}

/// The header brings a library's own `Path`, which unfolds to the type of paths, and a group that does not say `Path` is refused with a type of paths in the message. How that type is
/// written goes by the library's definition, which antt looks up by its name. It has entered with the header, so the check does not start over.
#[test]
fn the_headers_own_path_enters_with_the_header() {
    let lib = "abbrev pub Path {ℓ} : (A : Type ℓ) → A → A → Type ℓ\nPath A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\npub data N : Type 0 where\n  z : N\n  s : N → N\n\nabbrev pub same : (i : 𝕀) → N [ i = 0 ↦ z | i = 1 ↦ z ]\nsame = λ i. z\n";
    let top = "from Lib use Path, N, z, s, same\n\nabbrev pub fine : N\nfine = z\n";
    let edited = format!("{top}\nabbrev pub wrong : N\nwrong = same\n");
    let (before, after) = (
        [("Lib", lib), ("Top", top)],
        [("Lib", lib), ("Top", &*edited)],
    );
    let (by_need, whole) = both_ways("path", &before, &after, &["Lib", "Top"]);
    assert!(!whole.accepted() && by_need.first_attempt.is_none());
    assert!(holds(&by_need, "Lib.Path"));
}

/// The words for a missing case read the patterns that the header brings, in a group that names none of them.
#[test]
fn the_headers_patterns_enter_with_the_header() {
    let lib = format!("{A}\npattern abbrev pub two+ : N → N\ntwo+ n = s (s n)\n");
    let top = "from Lib use N, z, s, two+\n\nabbrev pub fine : N\nfine = z\n";
    let edited = format!("{top}\nd : N → N\nd z = z\n");
    let [before, after] = [top, &*edited].map(|top| [("Lib", &*lib), ("Top", top)]);
    let (by_need, whole) = both_ways("patterns", &before, &after, &["Lib", "Top"]);
    assert!(!whole.accepted() && by_need.first_attempt.is_none());
}

/// What a run under `allow_holes` says of holes: of each declaration that a report tells of, its status, its goals with their texts, and which holes and axioms stand under it.
fn said_of_holes(c: &LibraryChecked) -> Vec<String> {
    (c.modules
        .iter()
        .flat_map(|m| m.decls.iter().map(move |d| (m, d))))
    .map(|(m, d)| {
        let goals: Vec<_> = (d.goals.iter())
            .map(|g| (g.span, g.context_text(), g.goal_text()))
            .collect();
        format!(
            "{}.{} {:?} assumed {} goals {goals:?} on holes {:?} on axioms {:?}",
            m.name, d.name, d.status, d.assumed, d.depends_on_holes, d.depends_on_axioms
        )
    })
    .collect()
}

/// [`both_ways`] under `allow_holes`, the filling run too. Beside what that holds together: what is said of holes, and the kernel's list of what is assumed.
fn both_ways_over_holes(
    tag: &str,
    before: &[(&str, &str)],
    after: &[(&str, &str)],
    roots: &[&str],
) -> (LibraryChecked, LibraryChecked) {
    let room = Room::new(&format!("by-need-holes-{tag}"));
    let [filled, lean, full] = ["filled", "lean", "full"].map(|dir| room.0.join(dir));
    fn with_holes(
        dir: std::path::PathBuf,
        session_wanted: bool,
    ) -> impl FnOnce(crate::session::CheckOptions) -> crate::session::CheckOptions + Send {
        move |opts| crate::session::CheckOptions {
            allow_holes: true,
            ..over(dir, session_wanted)(opts)
        }
    }
    let cold = run_over(before, roots, with_holes(filled.clone(), true));
    let refused = |line: &String| line.contains("Rejected") || !line.contains("stopped None");
    assert!(
        !said(&cold).iter().any(refused),
        "PREMISE: {:#?}",
        said(&cold)
    );
    super::edits::copy_dir(&filled, &lean);
    super::edits::copy_dir(&filled, &full);
    let by_need = run_over(after, roots, with_holes(lean.clone(), false));
    let whole = run_over(after, roots, with_holes(full.clone(), true));
    assert_eq!(said(&by_need), said(&whole));
    assert_eq!(said_of_holes(&by_need), said_of_holes(&whole));
    // (What is said of holes does not hang on what the cache held: with nothing edited, each declaration that has a hole or rests on one is told as the run that
    // elaborated it told it, goals and all.)
    if before == after {
        let on_holes = |c: &LibraryChecked| -> Vec<String> {
            (said_of_holes(c).into_iter())
                .filter(|line| !line.contains("on holes []") || !line.contains("goals []"))
                .collect()
        };
        assert_eq!(on_holes(&by_need), on_holes(&cold));
    }
    assert_eq!(
        by_need.globals.trust_report().assumed,
        whole.globals.trust_report().assumed
    );
    assert!(files(&lean) == files(&full), "the two leave other files");
    assert!(by_need.first_attempt.is_none());
    (by_need, whole)
}

fn unopened(c: &LibraryChecked) -> Vec<&str> {
    use crate::session::CheckedFile;
    (c.modules.iter())
        .filter(|m| matches!(m.checked_file, CheckedFile::Held(how) if how.unopened()))
        .map(|m| m.name.as_str())
        .collect()
}

/// A hole, a definition of its module that rests on it, and one that nothing cites.
const HOLED: &str = "from A use N, y\n\nabbrev pub h : N\nh = ?\n\nabbrev pub k : N\nk = h\n\nabbrev pub idle : N\nidle = y\n";
/// It has no hole of its own, and stands above one.
const ABOVE: &str =
    "from A use N\nfrom H use h\n\nabbrev pub m : N\nm = h\n\nabbrev pub spare : N\nspare = h\n";
/// A hole whose signature rests on the hole below.
const HOLED_ABOVE: &str = "from A use N\nfrom H use h\n\nabbrev pub g : Id N h h\ng = ?\n";
/// It reaches no hole.
const CLEAR: &str = "from A use N, y\n\nabbrev pub c : N\nc = y\n";

/// Under `allow_holes` too a module is left unopened, and loaded by need if it is opened after all: but not one whose checked file states a hole, nor one that may rest on a hole, which are
/// loaded whole at their own turns. So every hole is in the kernel with all that can rest on it, and what rests on which is worked out as ever, and told. With nothing edited, the two
/// modules with holes and the one that rests on a hole are loaded, with what their items need, and the one that reaches none is left.
#[test]
fn under_allow_holes_a_file_that_states_a_hole_or_rests_on_one_is_loaded_whole_and_the_others_are_left()
 {
    let texts = [
        ("A", A),
        ("H", HOLED),
        ("M", ABOVE),
        ("G", HOLED_ABOVE),
        ("C", CLEAR),
    ];
    let roots = ["A", "H", "M", "G", "C"];
    let (by_need, whole) = both_ways_over_holes("left", &texts, &texts, &roots);
    assert_eq!(unopened(&by_need), ["C"]);
    assert_eq!(unopened(&whole), Vec::<&str>::new());
    let assumed = crate::session::trust_but_for_idle_axioms(&by_need.globals).assumed;
    assert_eq!(assumed, ["G.g".into(), "H.h".into()]);
    let of_g = said_of_holes(&by_need);
    assert!(
        of_g.iter()
            .any(|line| line.starts_with("G.g ") && line.contains("on holes [\"H.h\"]")),
        "{of_g:#?}"
    );
    // (a module with no hole of its own, taken from the cache: each declaration of it that rests on the hole has a row that says so)
    for name in ["M.m ", "M.spare "] {
        assert!(
            of_g.iter()
                .any(|line| line.starts_with(name) && line.contains("on holes [\"H.h\"]")),
            "{of_g:#?}"
        );
    }
    // (of the holed module's own declarations too, and none for the one that rests on no hole)
    assert!(
        of_g.iter().any(|line| line.starts_with("H.k ")),
        "{of_g:#?}"
    );
    assert!(
        !of_g.iter().any(|line| line.starts_with("H.idle ")),
        "{of_g:#?}"
    );
    // (all of a module with a hole, or that rests on one, and of the modules below what its items need; nothing of the other)
    for (name, there) in [
        ("H.idle", true),
        ("A.y", true),
        ("A.lone", false),
        ("M.m", true),
        ("C.c", false),
    ] {
        assert_eq!(holds(&by_need, name), there, "{name}");
        assert!(holds(&whole, name), "{name}");
    }
}

/// A module that reaches a hole by its imports, and none of whose kernel items can rest on it, is left unopened like any other: there is nothing to say of it. That is
/// read off its file's directory. `B` imports the module with the hole and cites what rests on no hole there; `R` cites the one definition of a loaded module that rests on none; `T`
/// stands above `B` alone. `M` and `S` do rest on the hole, and are loaded and told, `S` through `M`.
#[test]
fn under_allow_holes_a_module_above_a_hole_none_of_whose_items_can_rest_on_it_is_left() {
    let beside = "from A use N\nfrom H use idle\n\npub b : N\nb = idle\n";
    let mixed = "from A use N, y\nfrom H use h\n\npub m : N\nm = h\n\npub clean : N\nclean = y\n";
    let on_the_clean_one = "from A use N\nfrom M use clean\n\npub r : N\nr = clean\n";
    let on_the_other = "from A use N\nfrom M use m\n\npub s : N\ns = m\n";
    let higher = "from A use N\nfrom B use b\n\npub t : N\nt = b\n";
    let texts = [
        ("A", A),
        ("H", HOLED),
        ("B", beside),
        ("M", mixed),
        ("R", on_the_clean_one),
        ("S", on_the_other),
        ("T", higher),
    ];
    let roots = ["A", "H", "B", "M", "R", "S", "T"];
    let (by_need, _) = both_ways_over_holes("beside", &texts, &texts, &roots);
    let mut left = unopened(&by_need);
    left.sort();
    assert_eq!(left, ["B", "R", "T"]);
    let told = said_of_holes(&by_need);
    for (name, is_told) in [
        ("M.m ", true),
        ("S.s ", true),
        ("M.clean ", false),
        ("B.b ", false),
        ("R.r ", false),
        ("T.t ", false),
    ] {
        let on_the_hole =
            |line: &String| line.starts_with(name) && line.contains("on holes [\"H.h\"]");
        assert_eq!(told.iter().any(on_the_hole), is_told, "{name}: {told:#?}");
    }
    for (name, there) in [
        ("B.b", false),
        ("R.r", false),
        ("T.t", false),
        ("S.s", true),
    ] {
        assert_eq!(holds(&by_need, name), there, "{name}");
    }
}

/// The way to a hole may lead through another module's DATA TYPE or RECORD: `u` and `v` mention no definition at all. What reaches the module and mentions neither is left unopened.
#[test]
fn under_allow_holes_what_rests_on_a_hole_through_another_modules_type_is_told() {
    let holed = "from A use N\n\npub h : N\nh = ?\n";
    let types = "from A use N\nfrom H use h\n\npub data T : Type 0 where\n  mk : Id N h h → T\n\npub record R : Type 0 where\n  pub f : Id N h h\n";
    let by_the_data = "from D use T\n\npub u : T → T\nu t = t\n";
    let by_the_record = "from D use R\n\npub v : R → R\nv r = r\n";
    let texts = [
        ("A", A),
        ("H", holed),
        ("D", types),
        ("U", by_the_data),
        ("V", by_the_record),
        (
            "W",
            "from A use N\nfrom U use u\n\npub w : N → N\nw n = n\n",
        ),
    ];
    let roots = ["A", "H", "D", "U", "V", "W"];
    let (by_need, _) = both_ways_over_holes("types", &texts, &texts, &roots);
    assert_eq!(unopened(&by_need), ["W"]);
    let told = said_of_holes(&by_need);
    for name in ["D.T ", "D.R ", "U.u ", "V.v "] {
        let on_the_hole =
            |line: &String| line.starts_with(name) && line.contains("on holes [\"H.h\"]");
        assert!(told.iter().any(on_the_hole), "{name}: {told:#?}");
    }
}
