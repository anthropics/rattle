









































                panic!("{src}: {:?}", import.path);
            "antt-project.json",
            "{from}"
            "{segment}"
            ("-- one", Comment::Line),
            ("-- {- three", Comment::Line),
            ("-- {- three", Comment::Line),
            ("Empty", "data", What::Data),
            ("lo", "constructor", What::Constructor),
            ("mid", "constructor", What::Constructor),
            ("Pair", "record", What::Record),
            ("Pair.a_b", "field", field("a_b")),
            ("Pair.fst", "field", field("fst")),
            ("Pair.in", "field", field("in")),
            ("Pair.◌∙◌", "field", field("◌∙◌")),
            ("same", "def", What::Def),
            ("Tri", "data", What::Data),
            ("Tri·simp", "ruleset", What::Ruleset),
            ("twice", "def", What::Def),
            ("via-open", "def", What::Def),
            ("{- open -- ", OPEN)
            ("{- open -- ", OPEN),
            ("{- two {- in -} -- -}", CLOSED),
            ("{--}", CLOSED),
            ("{--}", CLOSED),
            (ROOTED, &[("L", "L")]),
            (ROOTED, &[("N", "N")]),
            (UNROOTED, &[("L", "L"), ("a", "a")]),
            (UNROOTED, &[("L", "L"), ("b", "b")]),
            (UNROOTED, &[("L", "L")]),
            (UNROOTED, &[("M", "M")]),
            .into_iter()
            .map(|(place, kind)| (place.text(src), kind)))
            // (a field has the spelling that the row's name has, not the written one)
            // (left out: `helper` and `hidden`, which have no `pub`, and `first`, which an `open` brings)
            // (the comparison tells two numerals apart)
            // (what is left of the leaf's whole path is the item's own name)
            asked("lib.A.Shut", from),
            assert_eq!(*import.module, texts.join("."), "{src}");
            assert_eq!(*rooted, leaf.rooted(src, &toks), "{src}");
            assert_eq!(ends, reported, "{src}");
            assert_eq!(of_the_number, of_the_digits, "{n}");
            assert_eq!(places.len(), ends.len() + 1, "{src}");
            assert_eq!(shape_with(shapes, shape.places), Some(k), "{name}");
            assert_ne!(another, of_the_digits, "{n}");
            check_module_name(&format!("m.{segment}")),
            goes_on: false,
            let another = defined(&mut entry, f, |g| g.numeral_of(n ^ 1, AT));
            let ends: Vec<u32> = segments.iter().map(|s| s.at.end).collect();
            let ImportPath::Written { rooted, segments } = &import.path else {
            let of_the_digits = defined(&mut entry, f, |g| g.numeral(digits, AT));
            let of_the_number = defined(&mut entry, f, |g| g.numeral_of(n, AT));
            let places = leaf.places(src, &toks);
            let reported: Vec<u32> = places[..ends.len()].iter().map(|p| p.end).collect();
            let texts: Vec<&str> = segments.iter().map(|(text, _)| *text).collect();
            module: None,
            Ok(()),
            private("lib.A", "Shut"),
            r#"{"name": "all", "mounts": {"a": "a", "b": "b"}}"#,
            words: check_module_name(name).expect_err(name),
            };
        "",
        ".x",
        "a -- one\nb {- two {- in -} -- -} c \"-- no {- no\" x--y {--} -- {- three\n{- open -- ";
        "a b.c",
        "A", "a_b", "x'", "ℕ", "·x", "0x1", "1_0", "--x", "_a", "→", "in", "where", "package",
        "a/b.c",
        "deriving",
        "deriving", "@3", "a b", "a/b", "a\\b", "a:b", "«a»", "a(b", "a\tb", "a\"b", "_", "?x",
        "deriving.x",
        "from L.a.b use syntax ⟦◌⟧\n",
        "from L.package.M use syntax ⟦◌⟧\n",
        "from L.«in».a_b use syntax ⟦◌⟧\n",
        "from package.L use syntax ⟦◌⟧\nfrom M use syntax ⟪◌⟫\nfrom package.N use syntax quote {◌}\n",
        "from package.L.a use syntax ⟦◌⟧\n",
        "from {- package. -} L use syntax ⟦◌⟧\n",
        "from «package».a use syntax ⟦◌⟧\n",
        "lib.NoText",
        "nowhere",
        "Prim",
        "Prim", "0",
        "Prim.Axiom",
        "Prim.Axiom.x",
        "Prim.Native",
        "Prim.Native.Nat",
        "Prim.Native.X.y.z",
        "Prim.Nope",
        "use L.{a.b.{syntax ⟦◌⟧}}\n",
        "use L.{a.{syntax ⟦◌⟧}, b.{syntax ⟪◌⟫}, syntax quote {◌}}\n",
        "use L.{x, a.{y, b.c.{z, syntax ⟦◌⟧ as ⟪◌⟫}}}\n",
        "use package.L.{a.{syntax ⟦◌⟧}, syntax ⟪◌⟫}\n",
        "«in».x",
        &[
        &[
        &[(ROOTED, &[("L", "L"), ("a", "a")]), (ROOTED, &[("L", "L")])],
        &[(ROOTED, &[("L", "L"), ("a", "a")])],
        &[(UNROOTED, &[("L", "L"), ("a", "a"), ("b", "b"), ("c", "c")])],
        &[(UNROOTED, &[("L", "L"), ("a", "a"), ("b", "b")])],
        &[(UNROOTED, &[("L", "L"), ("a", "a"), ("b", "b")])],
        &[(UNROOTED, &[("L", "L"), ("in", "«in»"), ("a_b", "a_b")])],
        &[(UNROOTED, &[("L", "L"), ("package", "package"), ("M", "M")])],
        &[(UNROOTED, &[("L", "L")])],
        &[(UNROOTED, &[("package", "«package»"), ("a", "a")])],
        (
        ("a/antt-project.json", r#"{"name": "a", "src": "."}"#),
        ("a/Lib.antt", ""),
        ("b/antt-project.json", r#"{"name": "b", "src": "."}"#),
        ("b/Lib.antt", "pub mod M\nmod P\npub mod Gone\n"),
        ("b/M.antt", ""),
        ("b/P.antt", ""),
        ("bad", "mod (\n"),
        ("bad.X", ""),
        ("given.K", ""),
        ("L.a.b", "a.b")
        ("lib", "pub mod A\nmod B\npub mod NoText\n"),
        ("lib.A", "pub mod Open\nmod Shut\n"),
        ("lib.A.Open", ""),
        ("lib.A.Shut", "pub mod Deep\n"),
        ("lib.A.Shut.Deep", ""),
        ("lib.B", "pub mod In\n"),
        ("lib.B.In", ""),
        ("src/Lib.antt", ""),
        (&*import.module, import.module_at.text(src)),
        (0, "0"),
        (1, "1"),
        (10, "10"),
        (1_000_000, "1000000"),
        (found
        (ROOTED, vec![("L", "L"), ("a", "a")]),
        (u128::MAX, "340282366920938463463374607431768211455"),
        (u64::MAX as u128, "18446744073709551615"),
        (UNROOTED, vec![("M", "M"), ("b", "b")]),
        ),
        );
        );
        ..GuestScope::default()
        .collect()
        .collect();
        .collect();
        .collect();
        .join(format!("who-may-name-{}", std::process::id()));
        .map(|r| (&*r.name, r.kind, r.what.clone()))
        .map(|u| (u.body.text(src), &*u.module, &u.path))
        .map(|u| (u.body.text(src), &*u.module, written(src, &u.path)))
        .map_or_else(std::env::temp_dir, std::path::PathBuf::from)
        .unwrap_or_else(|e| panic!("{}", e.render(src)));
        // (`NoText` is declared, and there is no text for it)
        // (no text for `given`: its children are given, each `pub`)
        // (the places are those of `comments`)
        [
        [
        [
        [("-- one", Comment::Line), ("{- two {- in -}", OPEN)]
        [("p", "M.b", m.clone()), ("q", "L.a", l), ("r", "M.b", m)]
        ]
        ]
        ]
        ],
        ],
        asked("lib.A.Shut.Deep", "other.X"),
        assert!(alone.starts_with(&format!("`{segment}`")), "{alone}");
        assert!(antt_elab::names::Name::atom(segment).is_ok(), "{segment}");
        assert_eq!(
        assert_eq!(
        assert_eq!(asked("lib.A.None", from), no_child("lib.A", "None", false));
        assert_eq!(asked("lib.A.Shut", from), Ok(()), "{from}");
        assert_eq!(asked("lib.A.Shut.Deep", from), Ok(()), "{from}");
        assert_eq!(asked("lib.B.In", from), Ok(()), "{from}");
        assert_eq!(asked("lib.None.Open", from), no_child("lib", "None", false));
        assert_eq!(asked(name), Err(refused), "{name}");
        assert_eq!(asked(name, "other.X"), Ok(()), "{name}");
        assert_eq!(asked(open, "other.X"), Ok(()), "{open}");
        assert_eq!(check_module_segment(segment), Ok(()), "{segment}");
        assert_eq!(Child::new("B", public), Child { name, public });
        assert_eq!(format!("`m.{}", &alone[1..]), in_a_name);
        assert_eq!(got, want, "{src}");
        assert_eq!(leaves.len(), imports.len(), "{src}");
        assert_eq!(places, comments(src, at));
        check_module_segment(""),
        check_module_segment("a.b"),
        child: child.into(),
        child: child.into(),
        children_given,
        children_given: false,
        Err("`a.b` is not one segment of a module's name: a dot separates two segments".into())
        Err("an empty segment of a module's name".into())
        field: field.into(),
        for (import, (_, segments)) in imports.iter().zip(&got) {
        for (k, shape) in shapes.iter().enumerate() {
        for (leaf, import) in leaves.iter().zip(&imports) {
        for (n, digits) in numbers {
        got,
        got,
        let (toks, cst) = antt_elab::parse_file(src, StackBudget::UNLIMITED).expect("parses");
        let alone = check_module_segment(segment).expect_err(segment);
        let f = names.name(&Name::read(F).expect("a name"), AT).expect("f");
        let found = comments_by_kind(src, at);
        let got: Vec<_> = imports.iter().map(|i| written(src, &i.path)).collect();
        let imports = syntax_of_the_header(src).expect("lexes");
        let imports = syntax_of_the_header(src).unwrap_or_else(|e| panic!("{}", e.render(src)));
        let in_a_name = check_module_name(&format!("m.{segment}")).expect_err(segment);
        let leaves: Vec<_> = cst.uses().into_iter().filter(|l| l.syntax).collect();
        let mut entry = Entry::open("M", &[], &mut NoModules, opts).expect("opens");
        let mut names = NameTable::new(F, brand);
        let name = String::from("B");
        let opts = CheckOptions::on(StackBudget::UNLIMITED);
        let path = dir.join(file);
        let places: Vec<Span> = found.iter().map(|(place, _)| *place).collect();
        let refused = WhyNot::InWords {
        let shapes = tactic.shapes();
        let want: Vec<_> = (stated.iter().map(|(r, s)| (*r, s.to_vec()))).collect();
        mode: Mode::Check,
        name: "⟦◌⟧".into(),
        named_from: None,
        panic!("a `use` line of the text wrote it: {path:?}");
        panic!("{:?}", asked("b.Gone.X"));
        panic!("{:?}", asked("bad.X", "other.X"));
        parent: parent.into(),
        parent: parent.into(),
        places,
        private("lib.A", "Shut")
        record: "Pair".into(),
        rename: None,
        shape(&[]),
        shape(&[List, Term]),
        shape(&[List, Word("at"), Term]),
        shape(&[List]),
        shown: "",
        std::fs::create_dir_all(path.parent().expect("in the folder")).expect("a folder");
        std::fs::write(path, text).expect("a file");
        unreachable!()
        uses: vec![GuestUse::new(path.into(), true, brings)],
        within(from("c \"")),
        within(Span::new(0, src.len())),
        within(to("{- two {- in -}")),
        }
        }
        }
        }
        };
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
    ("from L use syntax ⟦◌⟧\n", &[(UNROOTED, &[("L", "L")])]),
    (*rooted, segments.iter().map(segment).collect())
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
    );
    );
    );
    );
    );
    );
    );
    );
    );
    // (`a` does not declare `b`, so a path in `a` cannot begin with it)
    // (`Ok` says nothing of whether the module can be had: a module declared with no text, a name with no line above it, and what antt has built in)
    // (`package.` is no segment)
    // (a comment before the path is no part of the line's words)
    // (a group that has been closed is no part of a later leaf's path)
    // (all the places count, each as it is: no beginning of a shape, no other word, no other kind of place)
    // (below a module whose file is not there: its children cannot be seen)
    // (groups in groups: every group's path counts, and not the innermost alone)
    // (it is said of the line, and each line says it for itself)
    // (it may be a child of a native extension's module)
    // (the places are the import line's, not the use's)
    // (the word is a name where it is escaped, and in a later segment)
    // (what `module_at` gives for groups in groups, which is why a host could not cut the path out of the text by it)
    // `L at h`, `L t`, `L`, and nothing
    // a dot separates two segments, so what holds one is not ONE segment, though it can stand in a name
    // a header that cannot be read: in words
    // a name that no module can have is refused in `check_module_name`'s words: this resolver panics if it is asked to read one
    // children that are given and not declared by `mod` lines
    // each shape of each of antt's own tactics is found by its places
    // from another library: a chain of `pub mod` lines, and the first line on the way that is not `pub` is the reason
    // from beside it, and from a module whose name only begins with the same characters
    // from the module that declares a private child, and from below that module
    // it is refused as a whole name with that segment is, in the same words, which quote what was asked about
    // no such child, whoever asks
    // nor is anything before its start
    // nothing after the stretch's end is read: a block comment that the end cuts is not closed there, and a line comment is a line comment still
    // what is asked of the first segment alone is not asked here
    ] {
    ];
    ];
    ];
    ];
    ];
    ];
    ];
    assert!(check_module_name("Prim.a").is_err());
    assert!(resolve.resolve(Some("a"), "b.M").is_err());
    assert!(within(to("a ")).is_empty());
    assert!(words.starts_with(begins), "{words}");
    assert!(words.starts_with(begins), "{words}");
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(asked("b"), Ok(()));
    assert_eq!(asked("b.Gone"), Ok(()));
    assert_eq!(asked("b.M"), Ok(()));
    assert_eq!(asked("b.None"), no_child("b", "None", false));
    assert_eq!(asked("b.P"), private("b", "P"));
    assert_eq!(asked("given.K", "other.X"), Ok(()));
    assert_eq!(asked("given.Z", "other.X"), no_child("given", "Z", true));
    assert_eq!(asked("lib.A.Shut", "other.X"), private("lib.A", "Shut"));
    assert_eq!(asked("lib.B", "other.X"), private("lib", "B"));
    assert_eq!(asked("lib.B.In", "other.X"), private("lib", "B"));
    assert_eq!(asked("Prim.Native.X.y"), Ok(()));
    assert_eq!(check_module_name("m.a.b"), Ok(()));
    assert_eq!(ill_shaped(&shapes), None);
    assert_eq!(project.libraries[1].name, "a");
    assert_eq!(said, [("L.a.b", &ImportPath::Given)]);
    assert_eq!(said, [("x", "L.a.b", &ImportPath::Given)]);
    assert_eq!(segments[0].at.start as usize, src.find("M.b").unwrap());
    assert_eq!(shape_with(&shapes, &[]), Some(3));
    assert_eq!(shape_with(&shapes, &[List, Term]), Some(1));
    assert_eq!(shape_with(&shapes, &[List, Word("at"), Term]), Some(0));
    assert_eq!(shape_with(&shapes, &[List, Word("at")]), None);
    assert_eq!(shape_with(&shapes, &[List, Word("in"), Term]), None);
    assert_eq!(shape_with(&shapes, &[List]), Some(2));
    assert_eq!(shape_with(&shapes, &[Term]), None);
    assert_eq!(shape_with(&shapes[..3], &[]), None);
    assert_eq!(within(to("a -- o")), [("-- o", Comment::Line)]);
    body: impl FnOnce(&mut Group<'t>) -> Node,
    branded(|brand| {
    CheckOptions, Child, MemoryModules, Modules, NoModules, ProjectModules, may_name, prim_tactics,
    comments, comments_by_kind, syntax_of_the_header, uses_in_file, uses_in_term,
    comments_by_kind(src, Span::new(1, src.len()));
    const CLOSED: Comment = Comment::Block { closed: true };
    const OPEN: Comment = Comment::Block { closed: false };
    entry: &mut Entry<'t>,
    Err(WhyNot::NoSuchChild {
    Err(WhyNot::Private {
    f: NameRef<'t>,
    for (file, text) in files {
    for (name, tactic) in prim_tactics() {
    for (src, _) in HEADERS {
    for (src, stated) in HEADERS {
    for from in ["lib", "lib.B", "lib.AB", "lib.A·"] {
    for from in ["lib.A", "lib.A.Open", "lib.A.Shut", "lib.A.Shut.Deep"] {
    for from in ["other.X", "lib.A"] {
    for name in [
    for name in unfit {
    for open in ["lib", "lib.A", "lib.A.Open"] {
    for public in [true, false] {
    for segment in fit {
    for segment in unfit {
    g.clause(Lhs::Alias, body, Vec::new(), AT);
    g.function(f, ty).expect("well shaped")
    hidden : Tri
    hidden = b
    let (l, m) = (
    let (toks, cst) = antt_elab::parse_file(src, StackBudget::UNLIMITED)
    let begins = "whether `b.Gone` has a child module `X` cannot be seen: module `b.Gone`: ";
    let begins = "whether `bad` has a child module `X` cannot be seen: module `bad`: ";
    let body = body(&mut g);
    let brings = GuestBrings::Syntax {
    let dir = option_env!("CARGO_TARGET_TMPDIR")
    let Err(WhyNot::InWords { words, .. }) = asked("b.Gone.X") else {
    let Err(WhyNot::InWords { words, .. }) = asked("bad.X", "other.X") else {
    let field = |field: &str| What::Field {
    let files = [
    let fit = [
    let from = |what: &str| Span::new(src.find(what).unwrap(), src.len());
    let got: Vec<_> = (rows.iter())
    let got: Vec<_> = (uses.iter())
    let import = &syntax_of_the_header(src).expect("lexes")[0];
    let ImportPath::Written { rooted, segments } = path else {
    let ImportPath::Written { segments, .. } = &uses[0].path else {
    let mut asked = |name: &str| may_name(name, "a", &mut resolve, StackBudget::UNLIMITED);
    let mut builder = entry.builder();
    let mut g = builder.group(&[], &[]);
    let mut resolve = ProjectModules::new(project, 1);
    let numbers: [(u128, &str); 6] = [
    let path = ["L", "a", "b"].map(|name| Name::read(name).expect("a name"));
    let project = Project::read(&dir.join("antt-project.json")).expect("a project");
    let rows = exports::list("Lib.M", src, &toks, &cst);
    let said: Vec<_> = (uses.iter())
    let said: Vec<_> = syntax.iter().map(|s| (&*s.module, &s.path)).collect();
    let scope = GuestScope {
    let segment = |s: &'a antt_elab::token::PathSegment| (&*s.text, s.at.text(src));
    let shape = |places: &'static [Place]| Shape {
    let shapes = [
    let src =
    let src = "\
    let src = "\
    let src = "f ⟦x⟧";
    let src = "use L.{a.b.{syntax ⟦◌⟧}}\n";
    let src = "⟦ x";
    let syntax = scope.syntax();
    let texts = [
    let to = |what: &str| Span::new(0, src.find(what).unwrap() + what.len());
    let ty = g.interval(AT);
    let unfit = [
    let unfit = [
    let uses = uses_in_file(src).expect("lexes");
    let uses = uses_in_term(src, Span::new(0, src.len()), &syntax).expect("lexes");
    let within = |at: Span| -> Vec<(&str, Comment)> {
    may_name(name, from, &mut library(), StackBudget::UNLIMITED)
    MemoryModules((texts.into_iter().map(|(m, t)| (m.into(), t.into()))).collect())
    pub data Empty : Type 0 where
    pub via-open : Tri
    std::fs::remove_dir_all(&dir).ok();
    use Place::{List, Term, Word};
    via-open = first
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
    }
    }
    }
    })
    })
    });
    };
    };
    };
    };
    };
    };
    };
    };
    };
  kept : A
  lo mid : Tri
  mod _ (b : Tri) where
  mutual
  open p use fst as first
  pub a_b : A
  pub fst : A
  pub same : Tri
  pub «in» : A
  pub ◌∙◌ : A
  same = a
";
";
#[should_panic(expected = "comments_by_kind: no range of the text between characters")]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
) -> Built<'t> {
// ------------------------------------------------------------------------------- a child of a module
// ------------------------------------------------------------------------------- a comment's kind
// ------------------------------------------------------------------------------- a numeral from a number
// ------------------------------------------------------------------------------- a tactic's shape by its places
// ------------------------------------------------------------------------------- one segment of a module's name
// ------------------------------------------------------------------------------- the path of a syntax import
// ------------------------------------------------------------------------------- what an exported name is
// ------------------------------------------------------------------------------- who may name a module
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! module's name, a child of a module.
//! path of a text's syntax import, a comment's kind, what an exported name is, who may name a module, a numeral from a number, a tactic's shape by its places, one segment of a
//! What antt hands a host as data, through the public API alone, as a host uses it. Without these calls a host would take a string apart or go by a spelling: the
/// `f : 𝕀`, `f = body`.
/// `path`, which a text wrote, in that form.
/// A path as a test states it: whether it is rooted, and each segment's text with the segment as it is written.
/// A use of syntax has the path of the line that brought the syntax, whichever of several lines that is.
/// Each header, with the path of each of its syntax imports in the order written.
/// It says of a line what the parse tree's leaf says of it: `rooted` is [`antt_elab::cst::UseLeaf::rooted`], and each segment ends where the loader reports the beginning of the
/// Of a leaf that a host gives as data antt reports the module by its whole name, and its path as `ImportPath::Given`, with no segments.
/// Over a project's files, through the resolver that a check of them is handed. The libraries' declared dependencies are not asked about: that is the resolver's own question.
/// path that ends with it ([`antt_elab::cst::UseLeaf::places`]).
/// rooted. `module` is those segments joined, and `module_at` is the innermost group's place alone.
/// The path of a text's syntax import is handed over as the tokens have it: segment by segment, each at its place, over all the groups around the item, with whether the line is
];
const AT: Span = Span { start: 0, end: 1 };
const F: &str = "f";
const HEADERS: &[(&str, &[Stated])] = &[
const ROOTED: bool = true;
const UNROOTED: bool = false;
fn a_child_is_made_by_a_call() {
fn a_comment_comes_with_its_kind() {
fn a_line_given_as_data_has_no_segments() {
fn a_numeral_is_made_from_a_number() {
fn a_shape_is_found_by_its_places() {
fn a_stretch_that_cuts_a_character_is_a_misuse() {
fn a_use_of_syntax_has_the_path_of_its_import_line() {
fn an_exported_name_comes_with_what_it_is() {
fn asked(name: &str, from: &str) -> Result<(), WhyNot> {
fn defined<'t>(
fn library() -> MemoryModules {
fn no_child(parent: &str, child: &str, children_given: bool) -> Result<(), WhyNot> {
fn one_segment_of_a_modules_name_is_asked_about_by_itself() {
fn private(parent: &str, child: &str) -> Result<(), WhyNot> {
fn the_path_agrees_with_the_leaf_of_the_parse_tree() {
fn the_path_of_a_syntax_import_is_given_segment_by_segment() {
fn who_may_name_a_module_is_asked_with_no_session() {
fn who_may_name_a_module_of_a_projects_library() {
fn written<'a>(src: &'a str, path: &'a ImportPath) -> (bool, Vec<(&'a str, &'a str)>) {
from M.b use syntax ⟦◌⟧ as ⟪◌⟫
from package.L.a use syntax ⟦◌⟧
helper : Tri → Tri
helper t = t
mod _ (a : Tri) where
mod _ (p : Pair Tri) where
pub data Tri : Type 0 where
pub record Pair (A : Type 0) : Type 0 where
pub ruleset Tri·simp = (twice)
pub twice : Tri → Tri
twice t = t
type Stated = (bool, &'static [(&'static str, &'static str)]);
use antt_elab::build::{Group, Lhs, Node};
use antt_elab::exports::{self, What};
use antt_elab::message::WhyNot;
use antt_elab::names::{Name, NameRef, NameTable, branded};
use antt_elab::plugin::{
use antt_elab::project::{Project, check_module_name, check_module_segment};
use antt_elab::session::entry::{Built, Entry, GuestBrings, GuestScope, GuestUse};
use antt_elab::session::{
use antt_elab::span::Span;
use antt_elab::tactic::{Mode, Place, Shape, ill_shaped, shape_with};
use antt_elab::token::{Comment, ImportPath};
use antt_terms::StackBudget;
x = ⟪p⟫ ⟦q⟧ ⟪r⟫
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
}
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
