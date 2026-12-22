












                    (held.iter().map(|m| format!("{}: {}", m.0, m.1))).collect();
                    .count(),
                    .filter(|m| m.starts_with("A.") && !m.ends_with(": "))
                    assert_eq!(wrong.is_empty(), fine, "{name}, {deps:?}: {wrong}");
                    let wrong = &of(&held, name).1;
                    text("C.opt.Two.Map.St", "pub t : Type 0\nt = Type 0\n")
                "F.Root",
                "pub use F.Unit as a_b\npub from F.Unit use Unit as a_b\n",
                ("as-module", "S.opt.Opt.Map", ""),
                ("pub", "C.opt.Opt.Map.map", ""),
                *t[1].at("C.opt.Two.Map.St") =
                *t[3].at("S.opt") = built("S.opt", &[], &[("pub", "SP.opt.Opt", "")], &[])
                built("SP.anew", &[], &[("pub", "C.opt.Opt", "Zed")], &[]),
                built("SP.opt", &[], &[("pub", "C.opt.Opt", "")], &[]),
                cold.iter()
                each
                each.sort();
                for name in &roots {
                let cache = cache.then(|| (dir.0.clone(), way));
                let cache = Some((dir.0.clone(), way));
                let held = check(declaring(deps), trees.clone(), roots.clone(), cache);
                let held = check(project(), trees.clone(), roots.clone(), cache);
                let mut each: Vec<String> =
                unreachable!("a project")
                }
            "= C.opt.Opt.Map.St.t",
            "a child goes",
            "a module behind it is refused",
            "A.FineG1", "A.FineG3", "A.FineG4", "A.FineG5", "A.FineG8", "A.FineG9", "A.FineH1",
            "A.FineG5",
            "A.FineH2", "A.FineL1", "A.FineL2",
            "A.FineL2",
            "A.G1",
            "A.G2",
            "A.G3",
            "A.G4",
            "A.I1",
            "A.L1",
            "A.Leaf",
            "C.opt.Opt.Map.map",
            "m",
            "m",
            "map",
            "Opt.Map.map",
            "SP",
            "the child is private",
            "the row goes",
            "the row is `pub` again",
            "the row is private",
            "the row is turned back",
            "the row is turned",
            "Type 1",
            "Type 1",
            "Type 1",
            "Type 1",
            "Type 1",
            "Type 1",
            "{prints:#?}"
            &[
            &["C.opt.Opt.Map"],
            &["S.opt.Opt", "S.opt.Opt.Map.St"],
            &["S.opt.Opt.Map", "C.opt.Opt.Map.{map}"],
            &["S.opt.Opt.Map.St"],
            &["S.opt.Opt.Map.{map}", "!C.opt.Opt.Map.{map as m}"],
            &["S.opt.Opt.Map.{map}", "C.opt.Opt.Map.{map as m}"],
            &["S.opt.Opt.Map.{map}"],
            &[("as-module", "S.opt.Opt.Map", "")],
            &[("pub as-module", "S.opt.Opt.Map", "")],
            &[],
            &[],
            &[],
            &[],
            &[],
            ),
            );
            .with_lines(&[("as-item", "S.opt.Opt.Map.map", "")], &["S"]),
            .with_lines(&[("as-item", "S.opt.Opt.Map.map", "")], &[]),
            .with_lines(&[], &["C.opt.Opt.Map"]),
            ],
            ],
            assert_eq!(*cached, turn > 0 && wrong.is_empty(), "{name}, turn {turn}");
            assert_eq!(all(true), cold, "{what}");
            assert_eq!(all(true), cold, "{what}, once more");
            assert_eq!(wrong, &of(&cold, name).1, "{name}, turn {turn}");
            Box::new(move |t| *t[2].at("SP.opt") = row("C.opt.Opt")),
            Box::new(move |t| *t[2].at("SP.opt") = row("C.opt.Two")),
            Box::new(|t| *t[3].at("S.opt") = built("S.opt", &[], &[("", "SP.opt.Opt", "")], &[])),
            Box::new(|t| *t[3].at("S.opt") = built("S.opt", &[], &[], &[])),
            Box::new(|t| t[1].at("C.opt.Two.Map").public = false),
            Box::new(|t| t[1].mods.retain(|m| !m.name.starts_with("C.opt.Opt.Node"))),
            Box::new(|t| {
            Box::new(|t| {
            built("F.Face", &[], &[("pub", "F.Root.a_b", "")], &[]),
            built("F.Face2", &[], &[("pub", "F.Face.a_b", "")], &[]),
            built("S.anew", &[], &[("pub", "SP.anew.Zed", "")], &[]),
            built("S.opt", &[], &[("pub", "SP.opt.Opt", "")], &[]),
            built(m, &[], &[], &[("o", "")]),
            crate::session::print_modules(&names, &mut resolver(), CheckOptions::on(stack));
            edit(&mut trees);
            false => wrong.contains(told(name)),
            for _ in 0..2 {
            let (_, wrong, cached) = of(&warm, name);
            let a = Tree::new("A", controls());
            let all = |cache: bool| -> Vec<String> {
            let cold = all(false);
            let Files::Project(project, own) = project() else {
            let inner = Box::new(ProjectModules::new(project, own));
            node(&format!("{m}.Node")),
            over(inner, below().into_iter().chain([a]).collect())
            prints[1].1.contains("use S.opt.Opt.Map.St\n"),
            refused.push(
            shows(&format!("{m}.Map")),
            text(
            text("F.Unit", "abbrev pub Unit : Type 1\nUnit = Type 0\n"),
            text("F.Unit.Kid", TT),
            text(&format!("{m}.Hid"), TT).private(),
            text(&format!("{m}.Hid.Deep"), TT),
            text(&format!("{m}.Map.St"), TT),
            text(&format!("{m}.Node.Leaf"), TT),
            true => wrong.is_empty(),
            vec![
            }
            }),
            }),
            };
            };
        "A.G2" => "module `S.opt.Opt` has no `Map`",
        "A.G4" => "no module that this path begins with is at hand",
        "A.I1" => "module `C.opt.Opt.Map`: not found",
        "A.T1" | "A.G1" | "A.L1" => "module `C`: not found",
        "A.T2" | "A.G3" => "no module, record or data type `C.opt.Opt.Map` is in scope",
        "A.T3" => "no module is found by the path `C.opt.Opt.Map`",
        "A.T7" => "module `S.opt.Opt.Map` has no `Code`",
        "A.T8" => "module `S.opt` has no `Two`",
        "A.T9" => "nor is `t` a name of module `C.opt.Opt.Node`, which has no text",
        "F",
        "S",
        (
        (
        (
        (
        (
        (
        (
        (
        ("A", deps),
        ("as laid", Box::new(|_| {})),
        ("C", &[0]),
        ("CP", &[]),
        ("S", &[2]),
        ("SP", &[1]),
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
        ),
        ),
        ),
        ),
        );
        // (a leaf that ends at the row: its module is asked for by its own name, and by the path)
        // (a leaf that is not stated goes the way of a line, whatever else the module imports)
        // (a term does not go down by itself)
        // (the plug-in cites an item of the module behind the row, which it asks for by the module's own name)
        // (whatever else the run holds)
        [
        ]
        ]);
        ],
        ],
        _ => "is private to `C.opt.Opt`",
        assert!(
        assert!(as_it_should, "{name}: {wrong}");
        assert!(c.accepted(), "{prints:#?}");
        assert!(wrong.contains("import cycle"), "{name}: {wrong}");
        assert_eq!(&of(&alone, name).1, wrong, "{name}, alone");
        assert_eq!(as_texts.served().count(), names.len());
        assert_eq!(of(&held, root).1, "", "{root}");
        assert_eq!(refused, [0, 2, 7, 16, 0, 19, 0, 2, 19], "{}", said(way));
        axioms: Vec::new(),
        beside("A.T1", "from C.opt.Opt.Map use map as m", "m"),
        beside("A.T2", "", "C.opt.Opt.Map.map"),
        beside("A.T3", "", "package.C.opt.Opt.Map.map"),
        beside("A.T4", "from S.opt.Opt.Hid use t", "t"),
        beside("A.T5", "from S.opt.Opt.Hid.Deep use t", "t"),
        beside("A.T6", "", "S.opt.Opt.Hid.Deep.t"),
        beside("A.T7", "from S.opt.Opt.Map.Code use t", "t"),
        beside("A.T8", "from S.opt.Two.Map use map as m", "m"),
        beside("A.T9", "from S.opt.Opt.Node use t", "t"),
        both("A.Line", "from C.opt.Opt.Map use map as m", "m"),
        both("A.Term", "", "C.opt.Opt.Map.map"),
        built(
        built(
        built(
        built("A.FineL1", &[], &[("pub", "S.opt.Opt.Map.map", "")], &[]),
        built("A.L2", &[], &[("pub as-module", "S.opt.Opt.Hid", "")], &[]),
        built("F.R5", &[], &[("pub", "F.Face.a_b.Kid.t", "")], &[]),
        control(&dir.0);
        deps: deps.to_vec(),
        file: "antt-project.json".into(),
        for (deps, fine) in [(&[1, 3][..], true), (&[3], false), (&[1, 3], true)] {
        for (what, edit) in &edits {
        for name in &roots {
        ghost(
        ghost(
        ghost(
        ghost(
        ghost(
        ghost(
        ghost("A.FineG1", &["S.opt.Opt.Map.{map}"], "Type 1", "map"),
        ghost("A.FineG2", &["S.opt.Opt.Map"], "Type 1", "Map.map"),
        ghost("A.FineG3", &["S.opt.Opt.Map.St.{t}"], "Type 1", "t"),
        ghost("A.FineG4", &["S.opt.Opt.Node.Leaf.{t}"], "Type 1", "t"),
        ghost("A.FineG6", &["!S.opt.Opt.Map.{map}"], "Type 1", "map")
        ghost("A.FineG7", &["!S.opt.Opt.Map.{map}"], "Type 1", "map")
        ghost("A.FineG8", &["S.opt.Opt"], "Type 1", "= C.opt.Opt.o"),
        ghost("A.FineG9", &["S.opt.Opt as O"], "Type 1", "= S.opt.Opt.o"),
        ghost("A.FineH1", &["S.anew.Zed"], "Type 1", "= C.opt.Opt.o"),
        ghost("A.FineH2", &["S.anew.Zed"], "Type 1", "Zed.o"),
        ghost("A.G5", &["S.opt.Opt.Hid.{t}"], "Type 1", "t"),
        ghost("A.Lent", &["!C.opt.Opt.Map.{map}"], "Type 1", "map")
        let (control, wrong) = (name.starts_with("A.Fine"), &of(&cold, name).1);
        let (roots, dir) = (a.tried.clone(), TempDir::new("behind-rows-edits"));
        let a = Tree::new("A", Vec::new()).with(controls());
        let alone = check(project(), trees.clone(), vec![name.clone()], None);
        let as_it_should = match control {
        let c = check_modules(&names, &mut as_texts, CheckOptions::on(stack)).expect("it opens");
        let cache = Some((dir.0.clone(), way));
        let dir = TempDir::new("behind-rows-deps");
        let header = format!("from S.opt.Opt.Map use map\n{line}");
        let mut as_texts = crate::session::BuiltAsTexts::new(Box::new(resolver()), prints.clone());
        let mut refused = Vec::new();
        let mut trees: Vec<Tree> = below().into_iter().chain([a]).collect();
        let names = strings(&[
        let printed =
        let prints = printed.expect("it opens").prints.into_iter();
        let prints: Vec<(String, String)> = prints.map(|(name, p)| (name, p.text)).collect();
        let resolver = || {
        let warm = check(project(), trees.clone(), roots.clone(), cache);
        let wrong = &of(&held, name).1;
        let x = format!("x : Type 1\nx = {body}\n\ny : Type 1\ny = S.opt.Opt.Map.map\n");
        libraries: all.map(library).into(),
        mounts: Vec::new(),
        name: name.into(),
        native_extensions: Vec::new(),
        passes("A.c0", "S.opt.Opt"),
        passes("A.own", "A.own.X.Map"),
        passes("A.p", "A.q.X.Map"),
        passes("A.q", "A.p.X.Map"),
        s,
        source: Source::Plugin,
        text("A.Fine", "from A.c400.X.Map.St use t\n"),
        text("A.R1", "from A.p.X.St use t\n"),
        text("A.R2", "x : Type 1\nx = A.q.X.St.t\n"),
        text("A.R3", "from A.own.X.St use t\n"),
        text(name, &format!("from S.opt.Opt.Map use map\n{line}\n\n{x}"))
        text(name, &format!("{header}\n\nx : Type 1\nx = {body}\n"))
        text(name, &format!("{header}\n\nx : Type 1\nx = {body}\n"))
        text(name, &format!("{header}\n\nx : Type 1\nx = {body}\n"))
        Tree::new(
        Tree::new("C", [node("C.opt")].into_iter().chain(c).collect()),
        Tree::new("CP", vec![text("CP.Map", MAP), text("CP.Map.Code", TT)]),
        unread: Vec::new(),
        vec![
        vec![
        with("A.Fine1", "from S.opt.Opt.Map use map", "map"),
        with("A.Fine2", "use S.opt.Opt.Map", "Map.map"),
        with("A.Fine3", "", "S.opt.Opt.Map.map"),
        with("A.Fine4", "from S.opt.Opt.Map.St use t", "t"),
        with("A.Fine5", "use S.opt.Opt as O", "O.Map.St.t"),
        with("A.Fine6", "use S.opt.Opt as O\nfrom O.Map.St use t", "t"),
        with("A.Fine7", "from S.opt.Opt.Node.Leaf use t", "t"),
        with("A.FineL3", "from A.FineL2.Map.St use t", "t"),
        with("F.R1", "use F.Face.a_b", "a_b.Unit"),
        with("F.R2", "from F.Face.a_b.Kid use t", "t"),
        with("F.R3", "from F.Face2.a_b.Kid use t", "t"),
        with("F.R4", "", "F.Face2.a_b.Kid.t"),
        }
        }
        }
        };
        };
    )
    );
    *s.at("S") = built("S", &[], &[], &[]);
    .with(vec![
    // (how each is refused: at the library's name; as no path; for a private child; for a name that the facade lacks; for a leaf that leads to nothing at hand)
    ]
    ]
    ]);
    ]);
    ]);
    ];
    ];
    ];
    ];
    antt_terms::with_large_stack(|stack| {
    assert_eq!(of(&held, "A.Fine").1, "");
    declaring(&[3])
    Files::Project(project, 4)
    for (turn, way) in WAYS.into_iter().enumerate() {
    for name in &roots {
    for name in &roots[1..] {
    for root in &roots {
    for way in WAYS {
    for way in WAYS {
    let (roots, dir) = (a.tried.clone(), TempDir::new("behind-rows"));
    let a = Tree::new("A", below_a.into_iter().chain(chain).collect()).with(vec![
    let a = Tree::new("A", Vec::new()).with(controls()).with(attacks);
    let a = Tree::new("A", Vec::new()).with(vec![
    let all: [(&str, &[usize]); 5] = [
    let attacks = vec![
    let below_a = [
    let beside = |name: &str, line: &str, body: &str| {
    let both = |name: &str, line: &str, body: &str| {
    let c = ["C.opt.Opt", "C.opt.Two"].into_iter().flat_map(|m| {
    let chain = (1..=400).map(|k| passes(&format!("A.c{k}"), &format!("A.c{}.X", k - 1)));
    let cold = check(project(), trees.clone(), roots.clone(), None);
    let edits: Vec<Edit> = vec![
    let held = check(Files::memory(&[]), vec![tree], roots.clone(), None);
    let held = check(project(), trees, roots.clone(), None);
    let library = |(name, deps): (&str, &[usize])| Library {
    let mut s = Tree::new(
    let passes = |name: &str, path: &str| built(name, &[], &[("pub as-module", path, "X")], &[]);
    let project = Project {
    let roots = a.tried.clone();
    let roots = a.tried.clone();
    let roots = tree.tried.clone();
    let row = |to: &'static str| built("SP.opt", &[], &[("pub", to, "Opt")], &[]);
    let shows = |name: &str| built(name, &[], &[("pub as-item", "CP.Map.map", "")], &[]);
    let told = |name: &str| match name {
    let tree = Tree::new(
    let trees = below().into_iter().chain([a]).collect();
    let trees: Vec<Tree> = below().into_iter().chain([a]).collect();
    let trees: Vec<Tree> = below().into_iter().chain([a]).collect();
    let with = |name: &str, header: &str, body: &str| {
    let with = |name: &str, header: &str, body: &str| {
    type Edit = (&'static str, Box<dyn Fn(&mut Vec<Tree>)>);
    vec![
    vec![
    }
    }
    }
    }
    }
    }
    });
    });
    };
    };
    };
    };
    };
    };
    };
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Down from a module that a facade passes on, into a library that the reader does not declare. The libraries stand as Rattle's do: `C` is the facade over `CP`; `SP` declares `C` and
//! passes a module of it on; `S` is the facade over `SP`; `A` declares `S` alone.
/// A module that names `C.opt.Opt.Map` by its own path and comes to it behind a row too. While `A` declares `C` it is accepted. Its checked file does not outlive that.
/// A stated line of no form passes on an item and a module under one name, which it spells with the item's marks (a test of Rattle's). The way down from that row is read, marked or not.
/// All but `A`. `C.opt.Two` is built like `C.opt.Opt`.
/// Over a cache a check says what a check from nothing says, after each edit that moves where such a path leads.
/// Rows that go round in a circle end in the refusal of a cycle of imports. A long chain of rows is followed to its end.
/// The print of a filled module names what lies behind a row by the path through the row, and so reads back as a text of its library.
/// With `deps` for what `A` declares.
const MAP: &str = "abbrev pub map : Type 1\nmap = Type 0\n";
fn a_circle_of_rows_ends_and_a_chain_is_followed() {
fn a_file_that_names_a_module_both_ways_does_not_outlive_the_declared_dependency() {
fn a_path_goes_down_behind_a_facades_row_and_begins_nowhere_else() {
fn a_path_goes_down_behind_a_row_that_a_stated_line_spells_with_marks() {
fn a_print_goes_through_the_row() {
fn a_reader_is_held_to_the_row_and_to_the_child() {
fn below() -> Vec<Tree> {
fn controls() -> Vec<Mod> {
fn declaring(deps: &[usize]) -> Files {
fn project() -> Files {
use super::*;
}
}
}
}
}
}
}
}
}
}
