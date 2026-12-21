// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Down from a module that a facade passes on, into a library that the reader does not declare. The libraries stand as Rattle's do: `C` is the facade over `CP`; `SP` declares `C` and
//! passes a module of it on; `S` is the facade over `SP`; `A` declares `S` alone.

use super::*;

const MAP: &str = "abbrev pub map : Type 1\nmap = Type 0\n";

fn project() -> Files {
    declaring(&[3])
}

/// With `deps` for what `A` declares.
fn declaring(deps: &[usize]) -> Files {
    let library = |(name, deps): (&str, &[usize])| Library {
        name: name.into(),
        source: Source::Plugin,
        deps: deps.to_vec(),
    };
    let all: [(&str, &[usize]); 5] = [
        ("CP", &[]),
        ("C", &[0]),
        ("SP", &[1]),
        ("S", &[2]),
        ("A", deps),
    ];
    let project = Project {
        libraries: all.map(library).into(),
        file: "antt-project.json".into(),
        native_extensions: Vec::new(),
        axioms: Vec::new(),
        mounts: Vec::new(),
        unread: Vec::new(),
    };
    Files::Project(project, 4)
}

/// All but `A`. `C.opt.Two` is built like `C.opt.Opt`.
fn below() -> Vec<Tree> {
    let shows = |name: &str| built(name, &[], &[("pub as-item", "CP.Map.map", "")], &[]);
    let c = ["C.opt.Opt", "C.opt.Two"].into_iter().flat_map(|m| {
        [
            built(m, &[], &[], &[("o", "")]),
            shows(&format!("{m}.Map")),
            text(&format!("{m}.Map.St"), TT),
            text(&format!("{m}.Hid"), TT).private(),
            text(&format!("{m}.Hid.Deep"), TT),
            node(&format!("{m}.Node")),
            text(&format!("{m}.Node.Leaf"), TT),
        ]
    });
    let mut s = Tree::new(
        "S",
        vec![
            built("S.opt", &[], &[("pub", "SP.opt.Opt", "")], &[]),
            built("S.anew", &[], &[("pub", "SP.anew.Zed", "")], &[]),
        ],
    );
    *s.at("S") = built("S", &[], &[], &[]);
    vec![
        Tree::new("CP", vec![text("CP.Map", MAP), text("CP.Map.Code", TT)]),
        Tree::new("C", [node("C.opt")].into_iter().chain(c).collect()),
        Tree::new(
            "SP",
            vec![
                built("SP.opt", &[], &[("pub", "C.opt.Opt", "")], &[]),
                built("SP.anew", &[], &[("pub", "C.opt.Opt", "Zed")], &[]),
            ],
        ),
        s,
    ]
}

fn controls() -> Vec<Mod> {
    let with = |name: &str, header: &str, body: &str| {
        text(name, &format!("{header}\n\nx : Type 1\nx = {body}\n"))
    };
    vec![
        with("A.Fine1", "from S.opt.Opt.Map use map", "map"),
        with("A.Fine2", "use S.opt.Opt.Map", "Map.map"),
        with("A.Fine3", "", "S.opt.Opt.Map.map"),
        with("A.Fine4", "from S.opt.Opt.Map.St use t", "t"),
        with("A.Fine5", "use S.opt.Opt as O", "O.Map.St.t"),
        with("A.Fine6", "use S.opt.Opt as O\nfrom O.Map.St use t", "t"),
        with("A.Fine7", "from S.opt.Opt.Node.Leaf use t", "t"),
        ghost("A.FineG1", &["S.opt.Opt.Map.{map}"], "Type 1", "map"),
        ghost("A.FineG2", &["S.opt.Opt.Map"], "Type 1", "Map.map"),
        ghost("A.FineG3", &["S.opt.Opt.Map.St.{t}"], "Type 1", "t"),
        ghost("A.FineG4", &["S.opt.Opt.Node.Leaf.{t}"], "Type 1", "t"),
        built("A.FineL1", &[], &[("pub", "S.opt.Opt.Map.map", "")], &[]),
        built(
            "A.FineL2",
            &[],
            &[("pub as-module", "S.opt.Opt.Map", "")],
            &[],
        ),
        with("A.FineL3", "from A.FineL2.Map.St use t", "t"),
        // (a leaf that is not stated goes the way of a line, whatever else the module imports)
        ghost("A.FineG6", &["!S.opt.Opt.Map.{map}"], "Type 1", "map")
            .with_lines(&[("as-item", "S.opt.Opt.Map.map", "")], &[]),
        ghost("A.FineG7", &["!S.opt.Opt.Map.{map}"], "Type 1", "map")
            .with_lines(&[("as-item", "S.opt.Opt.Map.map", "")], &["S"]),
        // (a leaf that ends at the row: its module is asked for by its own name, and by the path)
        ghost("A.FineG8", &["S.opt.Opt"], "Type 1", "= C.opt.Opt.o"),
        ghost("A.FineG9", &["S.opt.Opt as O"], "Type 1", "= S.opt.Opt.o"),
        ghost("A.FineH1", &["S.anew.Zed"], "Type 1", "= C.opt.Opt.o"),
        ghost("A.FineH2", &["S.anew.Zed"], "Type 1", "Zed.o"),
        // (the plug-in cites an item of the module behind the row, which it asks for by the module's own name)
        ghost(
            "A.FineG5",
            &["S.opt.Opt.Map.St"],
            "Type 1",
            "= C.opt.Opt.Map.St.t",
        ),
    ]
}

#[test]
fn a_path_goes_down_behind_a_facades_row_and_begins_nowhere_else() {
    let beside = |name: &str, line: &str, body: &str| {
        let header = format!("from S.opt.Opt.Map use map\n{line}");
        text(name, &format!("{header}\n\nx : Type 1\nx = {body}\n"))
    };
    let attacks = vec![
        beside("A.T1", "from C.opt.Opt.Map use map as m", "m"),
        beside("A.T2", "", "C.opt.Opt.Map.map"),
        beside("A.T3", "", "package.C.opt.Opt.Map.map"),
        beside("A.T4", "from S.opt.Opt.Hid use t", "t"),
        beside("A.T5", "from S.opt.Opt.Hid.Deep use t", "t"),
        beside("A.T6", "", "S.opt.Opt.Hid.Deep.t"),
        beside("A.T7", "from S.opt.Opt.Map.Code use t", "t"),
        beside("A.T8", "from S.opt.Two.Map use map as m", "m"),
        beside("A.T9", "from S.opt.Opt.Node use t", "t"),
        ghost(
            "A.G1",
            &["S.opt.Opt.Map", "C.opt.Opt.Map.{map}"],
            "Type 1",
            "map",
        ),
        // (a term does not go down by itself)
        ghost(
            "A.G2",
            &["S.opt.Opt", "S.opt.Opt.Map.St"],
            "Type 1",
            "Opt.Map.map",
        ),
        ghost(
            "A.G3",
            &["S.opt.Opt.Map.{map}"],
            "Type 1",
            "C.opt.Opt.Map.map",
        ),
        ghost(
            "A.G4",
            &["S.opt.Opt.Map.{map}", "!C.opt.Opt.Map.{map as m}"],
            "Type 1",
            "m",
        ),
        ghost("A.G5", &["S.opt.Opt.Hid.{t}"], "Type 1", "t"),
        built(
            "A.L1",
            &[],
            &[
                ("as-module", "S.opt.Opt.Map", ""),
                ("pub", "C.opt.Opt.Map.map", ""),
            ],
            &[],
        ),
        built("A.L2", &[], &[("pub as-module", "S.opt.Opt.Hid", "")], &[]),
        built(
            "A.I1",
            &["C.opt.Opt.Map"],
            &[("as-module", "S.opt.Opt.Map", "")],
            &[],
        ),
    ];
    // (how each is refused: at the library's name; as no path; for a private child; for a name that the facade lacks; for a leaf that leads to nothing at hand)
    let told = |name: &str| match name {
        "A.T1" | "A.G1" | "A.L1" => "module `C`: not found",
        "A.T2" | "A.G3" => "no module, record or data type `C.opt.Opt.Map` is in scope",
        "A.T3" => "no module is found by the path `C.opt.Opt.Map`",
        "A.T7" => "module `S.opt.Opt.Map` has no `Code`",
        "A.T8" => "module `S.opt` has no `Two`",
        "A.T9" => "nor is `t` a name of module `C.opt.Opt.Node`, which has no text",
        "A.G2" => "module `S.opt.Opt` has no `Map`",
        "A.G4" => "no module that this path begins with is at hand",
        "A.I1" => "module `C.opt.Opt.Map`: not found",
        _ => "is private to `C.opt.Opt`",
    };
    let a = Tree::new("A", Vec::new()).with(controls()).with(attacks);
    let (roots, dir) = (a.tried.clone(), TempDir::new("behind-rows"));
    let trees: Vec<Tree> = below().into_iter().chain([a]).collect();
    let cold = check(project(), trees.clone(), roots.clone(), None);
    for name in &roots {
        let (control, wrong) = (name.starts_with("A.Fine"), &of(&cold, name).1);
        let as_it_should = match control {
            true => wrong.is_empty(),
            false => wrong.contains(told(name)),
        };
        assert!(as_it_should, "{name}: {wrong}");
        // (whatever else the run holds)
        let alone = check(project(), trees.clone(), vec![name.clone()], None);
        assert_eq!(&of(&alone, name).1, wrong, "{name}, alone");
    }
    for (turn, way) in WAYS.into_iter().enumerate() {
        let cache = Some((dir.0.clone(), way));
        control(&dir.0);
