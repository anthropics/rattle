// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A plug-in's root is a library whose modules come from code and not from a folder ([`crate::plugin`]). The host lists
//! the root in the project like any library, and for each module the plug-in states what a file would. So what holds for a
//! file's module holds for a plug-in's, by the same code: who may name it, what it may name, what its `mod` lines do, and
//! where its messages point.

use crate::build::Node;
use crate::fmt::FmtScope;
use crate::hash::Map;
use crate::plugin::{
    Bracket, BuiltModule, Filling, Plugin, PluginModule, Plugins, Refusal, Scope, WithPlugins,
};
use crate::project::{Library, Project, Source};
use crate::session::{
    Cache, CheckOptions, Child, LibraryChecked, MemoryModules, ModuleOrigin, Modules,
    ProjectModules, check_modules,
};
use std::sync::Arc;

/// What a module is made of.
#[derive(Clone, Copy)]
enum Made {
    /// nothing: a node that has children and no text
    Nothing,
    Text(&'static str),
    /// a text, and the file that it lies in
    File(&'static str, &'static str),
    /// no groups, and these imports stated
    Built(&'static [&'static str]),
    /// no groups, and these `use` lines stated. Its filling is refused, in words that list what [`Filling::imports`] lends: so a test hears of it
    Uses(&'static [&'static str]),
    /// no groups, and for each of these a line stated that passes a module on: `pub use PATH as NAME`
    Passes(&'static [(&'static str, &'static str)]),
}
use Made::{Built, File, Nothing, Passes, Text, Uses};

/// One module of a plug-in: its name; its children, each with whether it is `pub`, or `None` to have its `mod` lines read; and
/// what it is made of.
type Says = (&'static str, Option<&'static [(&'static str, bool)]>, Made);

/// A plug-in that says what it is given to say, and notes the modules that it is asked for.
struct Stated {
    root: &'static str,
    says: &'static [Says],
    asked: crate::tests::cells::RefCell<Vec<String>>,
}

impl Stated {
    fn new(root: &'static str, says: &'static [Says]) -> Arc<Stated> {
        let asked = Default::default();
        Arc::new(Stated { root, says, asked })
    }
}

impl Plugin for Stated {
    fn root(&self) -> &str {
        self.root
    }
    fn describe(&self) -> String {
        "a plug-in that states a tree".into()
    }
    fn children(&self, name: &str) -> Option<Vec<Child>> {
        let (_, children, _) = self.says.iter().find(|(module, ..)| *module == name)?;
        let child = |(name, public): &(&str, bool)| Child {
            name: name.to_string(),
            public: *public,
        };
        Some((*children)?.iter().map(child).collect())
    }
    fn module(&self, name: &str) -> Result<PluginModule, String> {
        self.asked.borrow_mut().push(name.to_string());
        let none = || format!("the plug-in makes no `{name}`");
        let (.., made) =
            (self.says.iter().find(|(module, ..)| *module == name)).ok_or_else(none)?;
        let built = match *made {
            Nothing => return Err(none()),
            // (the resolver behind the plug-in has it: [`holding`])
            Text(_) | File(..) => None,
            Built(imports) => Some(BuiltModule {
                stretches: Vec::new(),
                uses: Vec::new(),
                imports: (imports.iter())
                    .map(|module| crate::plugin::BuiltImport {
                        module: module.to_string(),
                        at: crate::span::Handle(1).into(),
                    })
                    .collect(),
                ..BuiltModule::default()
            }),
            Uses(paths) => Some(BuiltModule {
                stretches: Vec::new(),
                imports: Vec::new(),
                uses: (paths.iter())
                    .map(|path| crate::plugin::BuiltUse {
                        applied: Default::default(),
                        path: path.to_string(),
                        rename: None,
                        public: false,
                        unfoldable: false,
                        at: crate::span::Handle(1).into(),
                        form: None,
                    })
                    .collect(),
                ..BuiltModule::default()
            }),
            Passes(lines) => Some(BuiltModule {
                uses: (lines.iter())
                    .map(|(path, name)| crate::plugin::BuiltUse {
                        applied: Default::default(),
                        path: path.to_string(),
                        rename: Some(super::nm(name)),
                        public: true,
                        unfoldable: false,
                        at: crate::span::Handle(1).into(),
                        form: Some(crate::session::entry::LeafForm::Module),
                    })
                    .collect(),
                ..BuiltModule::default()
            }),
        };
        Ok(PluginModule {
            built,
            syntax: Vec::new(),
            identity: String::new(),
            keeps_its_imports: false,
        })
    }
    fn build(&self, _: &Bracket<'_>, _: &mut Scope<'_, '_, '_>) -> Result<Node, Refusal> {
        unreachable!("it exports no syntax")
    }
    fn format(&self, _: &Bracket<'_>, _: &mut FmtScope<'_>) -> Result<String, Refusal> {
        unreachable!("it exports no syntax")
    }
    fn fill<'t>(
        &self,
        name: &str,
        mut m: Filling<'_, 't>,
        _: crate::names::NameTable<'_, 't>,
    ) -> Result<(), Refusal> {
        let tells = |(module, _, made): &Says| *module == name && matches!(made, Uses(_));
        if !self.says.iter().any(tells) {
            return Ok(());
        }
        let lent: Vec<String> = (m.imports().iter())
            .map(|(line, found)| format!("{} {}", line.module, found.is_ok()))
            .collect();
        let at = crate::span::Span::default();
        Err(Refusal::new(at, format!("lent: {}", lent.join(", "))))
    }
}

/// `inner`, with the texts that the plug-ins of `trees` have and do not build held over it.
fn holding<'r>(inner: Box<dyn Modules + 'r>, trees: &[&[Says]]) -> Box<dyn Modules + 'r> {
    let mut held = crate::session::HeldTexts::new(inner);
    for (name, _, made) in trees.iter().copied().flatten() {
        match *made {
            Text(text) => held.hold(*name, text, None),
            File(text, path) => held.hold(*name, text, Some(path.into())),
            Nothing | Built(_) | Uses(_) | Passes(_) => {}
        }
    }
    Box::new(held)
}

/// What is wrong with the module `name` of `c`: what stopped it, or else the first error of a declaration of it. Empty: nothing.
fn wrong(c: &LibraryChecked, name: &str) -> String {
    let m = (c.module(name)).unwrap_or_else(|| panic!("{name} is reported"));
    let of_a_declaration = || m.decls.iter().flat_map(|d| &d.errors).next();
    (m.stopped.as_ref().or_else(of_a_declaration)).map_or(String::new(), |e| e.message.finding())
}

/// For each of `roots`, what is wrong with it when it is checked with the plug-ins `trees`, each given by its root and what it
/// says, beside the library modules `files`, which are held in memory.
fn checked(
    trees: &'static [(&'static str, &'static [Says])],
    files: &'static [(&'static str, &'static str)],
    roots: &'static [&'static str],
) -> Vec<String> {
    checked_and_told(trees, files, roots, wrong)
}

/// [`checked`], with what `told` tells of each of `roots`.
fn checked_and_told<T: Send + 'static>(
    trees: &'static [(&'static str, &'static [Says])],
    files: &'static [(&'static str, &'static str)],
    roots: &'static [&'static str],
    told: fn(&LibraryChecked, &str) -> T,
) -> Vec<T> {
    antt_terms::with_large_stack(move |stack| {
        let plugins = (trees.iter())
            .map(|(root, says)| Stated::new(root, says) as Arc<dyn Plugin>)
            .collect();
        let files = files.iter().map(|(n, s)| (n.to_string(), s.to_string()));
        let said: Vec<&[Says]> = trees.iter().map(|(_, says)| *says).collect();
        let inner = holding(Box::new(MemoryModules(Map::from_iter(files))), &said);
        let plugins = Plugins::new(plugins).expect("one for each root");
        let mut resolve = WithPlugins::new(inner, plugins).expect("each root is a library");
        let names: Vec<String> = roots.iter().map(|r| r.to_string()).collect();
        let c = check_modules(&names, &mut resolve, CheckOptions::on(stack)).expect("it opens");
        roots.iter().map(|root| told(&c, root)).collect()
    })
}

const T: &str = "pub t : Type 1\nt = Type 0\n";

/// What a child of `parent` is told that it wants, where the children of `parent` are stated and there is no `mod` line to mend.
fn given(parent: &str) -> String {
    format!(
        "it must be given as a `pub` child of `{parent}`, whose children are not declared by `mod` lines: the program that embeds antt gives them (`Plugin::children`)"
    )
}

/// `P` is a node with no text. `P.Hid` is private to it, and `P.A.Inner` to `P.A`. The plug-in makes `P.Loose`, and no parent
/// states it.
const P: &[Says] = &[
    (
        "P",
        Some(&[
            ("A", true),
            ("Hid", false),
            ("Passes", true),
            ("Clash", true),
            ("States", true),
        ]),
        Nothing,
    ),
    (
        "P.A",
        Some(&[("Inner", false), ("Open", true)]),
        Text("from P.Hid use t\n\npub a : Type 1\na = t\n"),
    ),
    ("P.Hid", Some(&[]), Text(T)),
    ("P.A.Inner", Some(&[]), Text(T)),
    (
        "P.A.Open",
        Some(&[]),
        Text("from P.A.Inner use t\nuse P.Hid as H\n\npub o : Type 1\no = t\n"),
    ),
    ("P.Loose", Some(&[]), Text(T)),
    ("P.Passes", Some(&[]), Text("pub use P.Hid as H\n")),
    ("P.Clash", Some(&[("t", true)]), Text(T)),
    ("P.Clash.t", Some(&[]), Text("")),
    ("P.States", Some(&[]), Built(&["P.Hid", "P.A"])),
];

/// A row that a host's line makes is a row like any other, and a child that a host gives is a child like any other. `H.m` is built, with `pub use H.p as PP` stated as data. `H.p` has the
/// child `B` by the plug-in's word, with no `mod` line. From `PP` a path goes down to `B`, which is fetched for it, whatever else the text names. A child that is
/// given as private stops it.
#[test]
fn a_path_goes_down_from_a_module_that_a_hosts_line_passes_on() {
    const H: &[Says] = &[
        (
            "H",
            Some(&[
                ("m", true),
                ("p", true),
                ("R1", true),
                ("R2", true),
                ("R3", true),
                ("R4", true),
            ]),
            Nothing,
        ),
        ("H.m", Some(&[]), Passes(&[("H.p", "PP")])),
        ("H.p", Some(&[("B", true), ("Hid", false)]), Text("")),
        ("H.p.B", Some(&[]), Text(T)),
        ("H.p.Hid", Some(&[]), Text(T)),
        ("H.R1", Some(&[]), Text("pub r : Type 1\nr = H.m.PP.B.t\n")),
        (
            "H.R2",
            Some(&[]),
            Text("use H.m.PP as Q2\n\npub r : Type 1\nr = Q2.B.t\n"),
        ),
        (
            "H.R3",
            Some(&[]),
            Text("use H.m.PP as Q2\n\npub r : Type 1\nr = Q2.B.t\n\npub s : Type 1\ns = H.p.B.t\n"),
        ),
        (
            "H.R4",
            Some(&[]),
            Text("use H.m.PP as Q2\n\npub r : Type 1\nr = Q2.Hid.t\n"),
        ),
    ];
    let said = checked(&[("H", H)], &[], &["H.R1", "H.R2", "H.R3", "H.R4"]);
    assert_eq!(said[..3], ["", "", ""]);
    assert_eq!(
        said[3],
        format!(
            "`Q2.Hid.t`: module `H.p.Hid` is private to `H.p` and the modules below it: to be named from `H.R4` {}",
            given("H.p")
        )
    );
}

/// A path that goes through a child which is given as private is refused for that, whatever other road has the lower module at hand: here a row that a host's line makes, `pub use H.A.Hid.Deep
/// as HD` in `H.A.In`, named behind a qualifier and by a whole path.
#[test]
fn a_path_through_a_child_that_is_given_as_private_is_refused_beside_a_hosts_row_for_the_lower_module()
 {
    const H: &[Says] = &[
        (
            "H",
            Some(&[("A", true), ("R1", true), ("R2", true), ("R3", true)]),
            Nothing,
        ),
        ("H.A", Some(&[("Hid", false), ("In", true)]), Text("")),
        ("H.A.Hid", Some(&[("Deep", true)]), Text("")),
        ("H.A.Hid.Deep", Some(&[]), Text(T)),
        ("H.A.In", Some(&[]), Passes(&[("H.A.Hid.Deep", "HD")])),
        (
            "H.R1",
            Some(&[]),
            Text("pub r : Type 1\nr = H.A.Hid.Deep.t\n"),
        ),
        (
            "H.R2",
            Some(&[]),
            Text(
                "use H.A.In.HD as Q\n\npub q : Type 1\nq = Q.t\n\npub r : Type 1\nr = H.A.Hid.Deep.t\n",
            ),
        ),
        (
            "H.R3",
            Some(&[]),
            Text("pub q : Type 1\nq = H.A.In.HD.t\n\npub r : Type 1\nr = H.A.Hid.Deep.t\n"),
        ),
    ];
    // (with the advice, which has the loader's reason)
    fn in_full(c: &LibraryChecked, name: &str) -> String {
        let m = c.module(name).expect("it is reported");
        let errors = m.decls.iter().flat_map(|d| &d.errors);
        errors.map(|e| e.message.to_string()).collect()
    }
    let said = checked_and_told(&[("H", H)], &[], &["H.R1", "H.R2", "H.R3"], in_full);
    let from = |reader: &str| said[0].replace("H.R1", reader);
    assert!(
        said[0].contains("the module `H.A.Hid` cannot be had: is private to `H.A`"),
        "{}",
        said[0]
    );
    assert_eq!(said[1..], [from("H.R2"), from("H.R3")]);
}

/// (a) A module of a plug-in's can be private, by the rule that files have: a child that is not `pub` is open to its parent and
/// the modules below that, and to nobody else. A module that no parent states is none. `pub use` passes on no private
/// module. A name of a module is not spelled like a child of it.
#[test]
fn a_plug_ins_module_is_named_by_the_rule_that_files_have() {
    let said = checked(
        &[("P", P)],
        &[
            ("M1", "from P.A use a\nfrom P.A.Open use o\n"),
            ("M2", "from P.Hid use t\n"),
            ("M3", "from P.A.Inner use t\n"),
            ("M4", "from P.Loose use t\n"),
            ("M5", "from P.Nope use t\n"),
            ("M6", "from P.A.Nope use syntax ⟦◌⟧\n"),
        ],
        &[
            "M1", "P.A", "P.A.Open", "M2", "M3", "M4", "M5", "P.Loose", "P.Passes", "P.Clash", "M6",
        ],
    );
    assert_eq!(said[..3], ["", "", ""]);
    assert_eq!(
        said[3],
        format!(
            "module `P.Hid`: is private to `P` and the modules below it: to be named from `M2` {}",
            given("P")
        )
    );
    assert_eq!(
        said[4],
        format!(
            "module `P.A.Inner`: is private to `P.A` and the modules below it: to be named from `M3` {}",
            given("P.A")
        )
    );
    // (where a path leaves the tree at a node with no text: the plug-in's own words, for the name and for the node)
    let no_text = |name: &str| {
        format!("nor is `{name}` a name of module `P`, which has no text: the plug-in makes no `P`")
    };
    assert_eq!(
        said[5],
        format!(
            "module `P.Loose`: `P` has no such child; {}",
            no_text("Loose")
        )
    );
    assert_eq!(
        said[6],
        format!(
            "module `P.Nope`: the plug-in makes no `P.Nope`; {}",
            no_text("Nope")
        )
    );
    // (asked for by name, as a host asks)
    assert!(
        said[7].ends_with(&format!(
            "module `P` has no child `Loose`, so `P.Loose` is no module: {}",
            given("P")
        )),
        "{}",
        said[7]
    );
    assert!(
        said[8]
            .contains("is private to `P` and the modules below it, so `pub use` cannot pass it on"),
        "{}",
        said[8]
    );
    assert!(
        said[9].contains("a child module of that name"),
        "{}",
        said[9]
    );
    // (what stands round a leaf marked `syntax` is a module, all of it)
    assert_eq!(
        said[10],
        "module `P.A.Nope`: module `P.A` has no child `Nope`, and only a module has syntax to give"
    );
}

/// (b) The same holds for the imports that a plug-in states for a module that it fills.
#[test]
fn a_stated_import_of_a_plug_ins_module_is_held_to_the_tree() {
    const Q: &[Says] = &[
        ("Q", Some(&[("B", true), ("C", true), ("D", true)]), Nothing),
        ("Q.B", Some(&[]), Built(&["P.Hid"])),
        ("Q.C", Some(&[]), Built(&["P.Loose"])),
        ("Q.D", None, Built(&["P.A"])),
    ];
    let said = checked(
        &[("P", P), ("Q", Q)],
        &[],
        &["P.States", "Q.D", "Q.B", "Q.C"],
    );
    assert_eq!(said[..2], ["", ""]);
    assert_eq!(
        said[2],
        format!(
            "module `P.Hid`: is private to `P` and the modules below it: to be named from elsewhere {}",
            given("P")
        )
    );
    assert_eq!(
        said[3],
        format!(
            "module `P.Loose`: module `P` has no child `Loose`, so it is no module: {}",
            given("P")
        )
    );
}

/// (d) `mod` lines work in a text that a plug-in serves: where it states no children for a module, they are read off the
/// module's header, as a file's are. A line whose child the plug-in does not make is refused in the plug-in's words.
#[test]
fn the_mod_lines_of_a_plug_ins_text_declare_its_children() {
    const R: &[Says] = &[
        ("R", None, Text("pub mod Kid\nmod Own\npub mod Gone\n")),
        (
            "R.Kid",
            None,
            Text("from R.Own use t\n\npub k : Type 1\nk = t\n"),
        ),
        ("R.Own", None, Text(T)),
    ];
    const S: &[Says] = &[("S", None, Text("pub mod Kid\n")), ("S.Kid", None, Text(T))];
    let said = checked(
        &[("R", R), ("S", S)],
        &[
            ("M1", "from S.Kid use t\n"),
            ("M2", "from R.Kid use k\n"),
            ("M3", "from R.Own use t\n"),
        ],
        &["S", "S.Kid", "M1", "R.Kid", "M2", "M3", "R"],
    );
    assert_eq!(said[..5], ["", "", "", "", ""]);
    assert_eq!(
        said[5],
        "module `R.Own`: is private to `R` and the modules below it: to be named from `M3` it wants `pub mod Own` in `R`"
    );
    assert!(
        said[6].contains("the plug-in makes no `R.Gone`"),
        "{}",
        said[6]
    );
}

/// A module that its plug-in has and does not build, and for which the host's resolver has no text, is refused in words that name both,
/// wherever its text is wanted. It is not taken for a node without text, which has no names but its children. (A path to a child that the
/// plug-in states goes by that statement, and reads no text on the way.)
#[test]
fn a_module_that_is_not_built_and_has_no_text_is_refused_for_good() {
    const W: &[Says] = &[
        ("W", Some(&[("Gone", true), ("Node", true)]), Nothing),
        // (its text is wanting: the resolver below holds none for it)
        ("W.Gone", Some(&[("Kid", true)]), Text("")),
        ("W.Gone.Kid", Some(&[]), Text(T)),
        // (the control: a node, of which the plug-in says that it has no such module)
        ("W.Node", Some(&[("Kid", true)]), Nothing),
        ("W.Node.Kid", Some(&[]), Text(T)),
    ];
    let said = antt_terms::with_large_stack(move |stack| {
        let plugins = Plugins::new(vec![Stated::new("W", W)]).expect("one");
        let mut held = crate::session::HeldTexts::new(Box::new(MemoryModules(Map::default())));
        for kid in ["W.Gone.Kid", "W.Node.Kid"] {
            held.hold(kid, T, None);
        }
        let mut resolve =
            WithPlugins::new(Box::new(held), plugins).expect("each root is a library");
        assert!(resolve.read("W.Gone").is_err() && resolve.wants_its_text("W.Gone"));
        assert!(resolve.read("W.Node").is_err() && !resolve.wants_its_text("W.Node"));
        [
            "from W.Gone use x\n",
            "from W.Gone.Kid use t\n",
            "from W.Node.Kid use t\n",
        ]
        .map(|text| {
            let c = crate::session::check_with(text, "M", &mut resolve, CheckOptions::on(stack));
            (c.stopped.as_ref()).map_or(String::new(), |e| e.message.finding())
        })
    });
    let wanting = "module `W.Gone`: its plug-in (a plug-in that states a tree) does not build it, and the host's resolver has no text for it (not found (no module `W.Gone` in this library)): the host is to hold the text in the resolver inside `WithPlugins` (`session::HeldTexts`), or the plug-in is to build the module";
    assert_eq!(said[0], wanting);
    assert_eq!(said[1..], ["", ""]);
}

/// What the host's resolver answers for a module that the plug-in does not build is a text. An answer that is itself a plug-in's module
/// is refused: the text of a built one is for places, and is no source.
#[test]
fn the_text_of_a_module_that_is_not_built_is_no_other_plug_ins() {
    const OUTER: &[Says] = &[
        ("N", Some(&[("M", true)]), Nothing),
        ("N.M", Some(&[]), Text("")),
    ];
    const INNER: &[Says] = &[
        ("N", Some(&[("M", true)]), Nothing),
        ("N.M", Some(&[]), Built(&[])),
    ];
    let one = |says| Plugins::new(vec![Stated::new("N", says) as Arc<dyn Plugin>]).expect("one");
    let none = Box::new(MemoryModules(Map::default()));
    let inner = WithPlugins::new(none, one(INNER)).expect("each root is a library");
    let mut resolve =
        WithPlugins::new(Box::new(inner), one(OUTER)).expect("each root is a library");
    let why = resolve.read("N.M").expect_err("no text");
    assert!(
        why.contains("(that resolver answered with a module of a plug-in of its own)"),
        "{why}"
    );
}

/// (g) The text of a module that its plug-in does not build comes with the file that it lies in, if the host's resolver says that, and
/// then a report names the file.
#[test]
fn a_plug_ins_text_states_its_file() {
    const F: &[Says] = &[
        ("F", Some(&[("In", true), ("Out", true)]), Nothing),
        ("F.In", Some(&[]), File(T, "/no/such/folder/In.antt")),
        ("F.Out", Some(&[]), Text(T)),
    ];
    let paths = antt_terms::with_large_stack(move |stack| {
        let plugins = Plugins::new(vec![Stated::new("F", F)]).expect("one");
        let inner = holding(Box::new(MemoryModules(Map::default())), &[F]);
        let mut resolve = WithPlugins::new(inner, plugins).expect("each root is a library");
        let roots = ["F.In".to_string(), "F.Out".to_string()];
        let c = check_modules(&roots, &mut resolve, CheckOptions::on(stack)).expect("it opens");
        roots.map(|root| c.module(&root).expect("reported").path.clone())
    });
    assert_eq!(paths, [Some("/no/such/folder/In.antt".into()), None]);
}

/// The text of a plug-in's module is hashed with what the plug-in states of it. So where its header is read for a walk, no file is
/// held to what was read: an editor would take the file for changed at every look.
#[test]
fn the_header_of_a_plug_ins_text_is_held_to_no_file() {
    const N: &[Says] = &[
        ("N", None, File("pub mod Kid\n", "/no/such/folder/N.antt")),
        ("N.Kid", None, File(T, "/no/such/folder/N/Kid.antt")),
    ];
    let headers = antt_terms::with_large_stack(move |stack| {
        let plugins = Plugins::new(vec![Stated::new("N", N)]).expect("one");
        let inner = holding(Box::new(MemoryModules(Map::default())), &[N]);
        let mut resolve = WithPlugins::new(inner, plugins).expect("each root is a library");
        let opts = CheckOptions::on(stack);
        let c = crate::session::check_with("from N.Kid use t\n", "M", &mut resolve, opts);
        assert!(c.accepted(), "{:?}", c.stopped);
        c.headers
    });
    let read: Vec<_> = (headers.iter().map(|h| (h.name.as_str(), h.path.clone()))).collect();
    assert_eq!(read, [("N", None), ("N.Kid", None)]);
}

/// A plug-in is asked for a module at most once through one resolver, however often the module's text is wanted or it is
/// asked whether the module can be had; and again once what the resolver kept is emptied.
#[test]
fn a_plug_in_is_asked_for_a_module_once() {
    /// Texts in memory, and what has been seen through this resolver.
    struct Keeping(MemoryModules, crate::session::Kept);
    impl Modules for Keeping {
        fn read(&mut self, name: &str) -> Result<crate::session::ModuleText, String> {
            self.0.read(name)
        }
        fn kept(&mut self) -> Option<&mut crate::session::Kept> {
            Some(&mut self.1)
        }
    }
    let none = || MemoryModules(Map::default());
    let inners: [Box<dyn Modules>; 2] = [
        Box::new(Keeping(none(), Default::default())),
        Box::new(none()),
    ];
    for (keeps, inner) in [true, false].into_iter().zip(inners) {
        let inner = holding(inner, &[P]);
        let plugin = Stated::new("P", P);
        let plugins = Plugins::new(vec![Arc::clone(&plugin) as Arc<dyn Plugin>]).expect("one");
        let mut resolve = WithPlugins::new(inner, plugins).expect("each root is a library");
        for _ in 0..3 {
            assert!(resolve.read("P.Hid").is_ok() && resolve.no_module("P.Hid").is_none());
            assert!(resolve.read("P").is_err() && resolve.no_module("P").is_some());
        }
        assert_eq!(plugin.asked.take(), ["P.Hid", "P"]);
        // (what the resolver inside keeps is reached through the texts that are held over it)
        assert_eq!(resolve.kept().is_some(), keeps);
        // (a resolver that keeps nothing is handed no memo for its own modules, and has nothing to empty)
        if let Some(kept) = resolve.kept() {
            kept.forget();
            assert!(resolve.read("P.Hid").is_ok());
            assert_eq!(plugin.asked.take(), ["P.Hid"]);
        }
    }
}

// ----------------------------------------------------------------------------- beside a project

/// A project on disk, removed on drop: the libraries `app`, `other`, `base` and `far` of files.
struct OnDisk(std::path::PathBuf);

impl Drop for OnDisk {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// What the children of `Sample` are, as a rule.
const CHILDREN: &[(&str, bool)] = &[
    ("Base", true),
    ("Far", true),
    ("Back", true),
    ("Own", false),
    ("Node", true),
    ("Open", true),
    ("Passes", true),
];

/// The modules below `Sample`.
const BELOW: [Says; 9] = [
    (
        "Sample.Base",
        Some(&[]),
        Text(
            "from base.Nat use ℕ, suc, zero\nfrom Sample.Own use t\n\nabbrev pub one : ℕ\none = suc zero\n",
        ),
    ),
    ("Sample.Own", Some(&[]), Text(T)),
    ("Sample.Own.t", Some(&[]), Text("")),
    ("Sample.Far", Some(&[]), Text("use far.Away\n")),
    ("Sample.Back", Some(&[]), Built(&["app.Two"])),
    ("Sample.Node", None, Text("pub mod Kid\n")),
    ("Sample.Node.Kid", None, Text(T)),
    ("Sample.Open", Some(&[]), Text(T)),
    (
        "Sample.Passes",
        Some(&[]),
        Text("pub use Sample.Open as O\n"),
    ),
];

/// `Sample`, a node with no text that has the children `children`, and the modules below it.
const fn sample(children: &'static [(&'static str, bool)]) -> [Says; 10] {
    let [a, b, c, d, e, f, g, h, i] = BELOW;
    [
        ("Sample", Some(children), Nothing),
        a,
        b,
        c,
        d,
        e,
        f,
        g,
        h,
        i,
    ]
}

const SAMPLE: &[Says] = &sample(CHILDREN);

/// A second root, which declares `Sample` and `base`.
const SECOND: &[Says] = &[
    ("Second", Some(&[("Ok", true), ("Hid", true)]), Nothing),
    ("Second.Ok", None, Built(&["Sample.Base", "base.Nat"])),
    ("Second.Hid", None, Built(&["Sample.Own"])),
];

/// One module that a session held: its name, what is wrong with it, whether it came from the cache, and the library that
/// its report states.
type Held = (String, String, bool, Option<String>);

fn of(all: &[Held], name: &str) -> Held {
    let found = all.iter().find(|m| m.0 == name);
    found.unwrap_or_else(|| panic!("{name}: {all:?}")).clone()
}

impl OnDisk {
    fn new(tag: &str) -> OnDisk {
        let dir =
            std::env::temp_dir().join(format!("antt-plugin-tree-{tag}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let write = |rel: &str, text: &str| {
            let p = dir.join(rel);
            std::fs::create_dir_all(p.parent().unwrap()).unwrap();
            // (with the `mod` lines that make each file a module of its library)
            super::tree::write(&p, text).unwrap();
        };
        write(
            "antt-project.json",
            r#"{"name": "all", "mounts": {"app": "app", "other": "other", "base": "base", "far": "far"}}"#,
        );
        write("src/Lib.antt", "");
        write(
            "app/antt-project.json",
            r#"{"name": "app", "src": ".", "mounts": {"base": "../base"}}"#,
        );
        write(
            "other/antt-project.json",
            r#"{"name": "other", "src": ".", "mounts": {"base": "../base"}}"#,
        );
        write("base/antt-project.json", r#"{"name": "base", "src": "."}"#);
        write("far/antt-project.json", r#"{"name": "far", "src": "."}"#);
        write(
            "base/Nat.antt",
            "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n",
        );
        write("base/Uses.antt", "from Sample.Base use one\n");
        let two = "from base.Nat use ℕ, suc\nfrom Sample.Base use one\n\nabbrev pub two : ℕ\ntwo = suc one\n";
        write("app/Two.antt", two);
        write("app/Private.antt", "from Sample.Own use t\n");
        write("app/Kid.antt", "from Sample.Node.Kid use t\n");
        write("other/Two.antt", two);
        write("far/Away.antt", "");
        write("far/Uses.antt", "from Sample.Base use one\n");
        OnDisk(dir)
    }

    /// The project as the host lists it: with `Sample`, which declares `base`, and `Second`, which declares `Sample` and `base`. Each
    /// library of `declaring` declares `Sample` too.
    fn project(&self, declaring: &[&str]) -> Project {
        let mut project =
            Project::read(&self.0.join("antt-project.json")).expect("the project file");
        let at = |p: &Project, name: &str| p.library(name).expect("a library");
        let (base, sample) = (at(&project, "base"), project.libraries.len());
        for (name, deps) in [("Sample", vec![base]), ("Second", vec![sample, base])] {
            project.libraries.push(Library {
                name: name.into(),
                source: Source::Plugin,
                deps,
            });
        }
        for name in declaring {
            let library = at(&project, name);
            project.libraries[library].deps.push(sample);
        }
        project
    }

    /// The modules `roots`, as a module of the library `library` writes them, checked in a session of that library over the one
    /// cache, with `Sample` saying `says` and the libraries `declaring` declaring it: each module that the session held, and the
    /// plug-ins behind the run, each with its modules.
    fn check_under(
        &self,
        library: &'static str,
        roots: &'static [&'static str],
        says: &'static [Says],
        declaring: &[&str],
    ) -> (Vec<Held>, Vec<crate::plugin::Behind>) {
        let (project, dir) = (self.project(declaring), self.0.join("cache"));
        antt_terms::with_large_stack(move |stack| {
            let own = project.library(library).expect("a library");
            let plugins: Vec<Arc<dyn Plugin>> =
                vec![Stated::new("Sample", says), Stated::new("Second", SECOND)];
            let plugins = Plugins::new(plugins).expect("one for each root");
            let inner = holding(Box::new(ProjectModules::new(project, own)), &[says, SECOND]);
            let mut resolve = WithPlugins::new(inner, plugins).expect("each root is a library");
            // (in a drawn order, so that the checked files are fetched ahead)
            let opts = CheckOptions {
                cache: Some(Cache { dir, threads: 0 }),
                places: Some(Arc::new(crate::session::Drawn(2, 1))),
                ..CheckOptions::on(stack)
            };
            let roots: Vec<String> = roots.iter().map(|r| r.to_string()).collect();
            let c = check_modules(&roots, &mut resolve, opts).expect("it opens");
            let held = (c.modules.iter())
                .map(|m| {
                    let cached = matches!(m.origin, ModuleOrigin::Artifact { .. });
                    (
                        m.name.clone(),
                        wrong(&c, &m.name),
                        cached,
                        m.library.clone(),
                    )
                })
                .collect();
            (held, c.plugins())
        })
    }

    fn check(&self, library: &'static str, roots: &'static [&'static str]) -> Vec<Held> {
        self.check_under(library, roots, SAMPLE, &["app", "other"])
            .0
    }
}

/// (c) A plug-in's root is a library of the project. A library that declares it names its modules, and one that does not
/// cannot. Its own modules name those of the libraries that it declares, and their own library's, whoever's
/// session it is. One checked file of a module of it serves the sessions of two libraries.
#[test]
fn a_plug_ins_root_is_a_library_with_dependencies() {
    let disk = OnDisk::new("deps");
    let app = disk.check("app", &["Two", "Private", "Kid"]);
    for name in ["base.Nat", "Sample.Own", "Sample.Base", "app.Two"] {
        assert_eq!(of(&app, name).1, "", "{name}");
    }
    assert_eq!(of(&app, "Sample.Base").3.as_deref(), Some("Sample"));
    // (a) the tree holds across libraries, as for files; (d) and so do the `mod` lines of a plug-in's text
    let private = of(&app, "app.Private").1;
    assert!(
        private.contains("is private to `Sample` and the modules below it"),
        "{private}"
    );
    assert_eq!(of(&app, "app.Kid").1, "");
    // (made in `app`'s session, loaded in `other`'s)
    let other = disk.check("other", &["Two"]);
    assert_eq!(of(&other, "other.Two").1, "");
    assert!(!of(&app, "Sample.Base").2 && of(&other, "Sample.Base").2);
    // a library that does not declare the root: one that the root depends on, and one apart
    let base = of(&disk.check("base", &["Uses"]), "base.Uses").1;
    assert!(
        base.contains("`Sample` is a library of this project that itself depends on `base`"),
        "{base}"
    );
    let far = of(&disk.check("far", &["Uses"]), "far.Uses").1;
    assert!(
        far.contains("`Sample` is a library of this project that library `far` does not declare as a dependency"),
        "{far}"
    );
    // the session's own library may be the plug-in's: its modules are then the session's own, and the run still rests on it
    let (own, behind) = disk.check_under(
        "Sample",
        &["Base", "Far", "Back"],
        SAMPLE,
        &["app", "other"],
    );
    assert_eq!(
        of(&own, "Sample.Base"),
        ("Sample.Base".into(), String::new(), true, None)
    );
    let [behind] = &behind[..] else {
        panic!("one plug-in: {behind:?}")
    };
    assert_eq!(behind.root, "Sample");
    assert!(
        behind.modules.contains(&"Sample.Base".to_string()),
        "{behind:?}"
    );
    // what the root does not declare, its modules cannot name: in a text, and in a stated import
    let far = of(&own, "Sample.Far").1;
    assert!(
        far.contains("`far` is no child of the module that writes it and no module that a `use` line of it brings, and it is neither this library's name nor that of a library that it declares as a dependency"),
        "{far}"
    );
    let back = of(&own, "Sample.Back").1;
    assert!(
        back.starts_with("module `app.Two`: ")
            && back.contains("`app` is no child of the module that writes it and no module that a `use` line of it brings, and it is neither this library's name nor that of a library that it declares as a dependency"),
        "{back}"
    );
}

/// (b) under a project: an import that is stated for a module of one root is held to the other root's tree, and to what its own
/// root declares.
#[test]
fn a_stated_import_is_held_to_the_tree_of_another_root() {
    let disk = OnDisk::new("stated");
    let second = disk.check("Second", &["Ok", "Hid"]);
    assert_eq!(of(&second, "Second.Ok").1, "");
    assert_eq!(
        of(&second, "Second.Hid").1,
        format!(
            "module `Sample.Own`: is private to `Sample` and the modules below it: to be named from elsewhere {}",
            given("Sample")
        )
    );
}

/// No checked file outlives what the plug-in states or what the project declares, though no text has moved: who may name what
/// is worked out anew in every run.
#[test]
fn a_checked_file_does_not_outlive_the_tree_or_the_dependencies() {
    const fn with(base: bool, open: bool) -> [(&'static str, bool); 7] {
        let mut children = [("", false); 7];
        let mut k = 0;
        while k < 7 {
            children[k] = CHILDREN[k];
            k += 1;
        }
        (children[0].1, children[5].1) = (base, open);
        children
    }
    const BASE_PRIVATE: &[Says] = &sample(&with(false, true));
    const OPEN_PRIVATE: &[Says] = &sample(&with(true, false));
    const BASE_UNSTATED: &[Says] = &sample(&[("Own", false), ("Open", true), ("Passes", true)]);
    /// (`Sample.Own`, which declares `t`, has a child `t`)
    const A_CHILD_COMES: &[Says] = &{
        let mut says = sample(CHILDREN);
        says[2].1 = Some(&[("t", true)]);
        says
    };
    let disk = OnDisk::new("outlives");
    let both: &[&str] = &["app", "other"];
    let run = |says, declaring: &[&str]| {
        let roots = &["Two", "Sample.Passes", "Sample.Base", "Sample.Own"];
        disk.check_under("app", roots, says, declaring).0
    };
    // (the first state, checked until every module comes from the cache: so each change below meets checked files that are good)
    let warm = || {
        let names = ["app.Two", "Sample.Passes", "Sample.Base", "Sample.Own"];
        for cached in [None, Some(true)] {
            let held = run(SAMPLE, both);
            for name in names {
                let (_, wrong, from_cache, _) = of(&held, name);
                assert_eq!((wrong.as_str(), name), ("", name));
                assert!(cached.is_none_or(|c| c == from_cache), "{name}: {held:?}");
            }
        }
    };
    warm();
    let why = of(&run(BASE_PRIVATE, both), "app.Two").1;
    assert!(
        why.contains("module `Sample.Base`: is private to `Sample`"),
        "{why}"
    );
    warm();
    let why = of(&run(BASE_UNSTATED, both), "app.Two").1;
    assert!(
        why.contains("module `Sample.Base`: `Sample` has no such child"),
        "{why}"
    );
    warm();
    let why = of(&run(SAMPLE, &["other"]), "app.Two").1;
    assert!(
        why.contains("library `app` does not declare as a dependency"),
        "{why}"
    );
    warm();
    let why = of(&run(OPEN_PRIVATE, both), "Sample.Passes").1;
    assert!(why.contains("so `pub use` cannot pass it on"), "{why}");
    warm();
    let why = of(&run(A_CHILD_COMES, both), "Sample.Own").1;
    assert!(why.contains("a child module of that name"), "{why}");
    warm();
}

/// A module whose children are given is loaded from the cache like any other, though it brings a child of its own in under the child's
/// own name: that row is no clash with the child ([`crate::artifact::Stated::row_spellings`]).
#[test]
fn a_module_that_passes_on_a_given_child_is_loaded_from_the_cache() {
    const HOLDS: &[Says] = &[
        ("Sample", Some(&[("Holds", true)]), Nothing),
        (
            "Sample.Holds",
            Some(&[("Kid", true)]),
            Text("pub use Sample.Holds.Kid\n"),
        ),
        ("Sample.Holds.Kid", Some(&[]), Text(T)),
    ];
    let disk = OnDisk::new("passes-on-a-child");
    for cached in [false, true] {
        let held = (disk.check_under("app", &["Sample.Holds"], HOLDS, &["app", "other"])).0;
        for name in ["Sample.Holds", "Sample.Holds.Kid"] {
            let (_, wrong, from_cache, _) = of(&held, name);
            assert_eq!(
                (wrong.as_str(), from_cache),
                ("", cached),
                "{name}: {held:?}"
            );
        }
    }
}

/// Over a project's files, a text that the host forgot to hold is told as that. The files' resolver would say that no plug-in is
/// registered for the library, which is untrue here, and is left out.
#[test]
fn a_text_that_is_not_held_over_a_project_is_told_as_that() {
    let disk = OnDisk::new("not-held");
    let project = disk.project(&["app", "other"]);
    let own = project.library("app").expect("a library");
    let plugins: Vec<Arc<dyn Plugin>> =
        vec![Stated::new("Sample", SAMPLE), Stated::new("Second", SECOND)];
    let plugins = Plugins::new(plugins).expect("one for each root");
    let inner = Box::new(ProjectModules::new(project, own));
    let mut resolve = WithPlugins::new(inner, plugins).expect("each root is a library");
    assert_eq!(
        resolve.read("Sample.Open").expect_err("nobody holds it"),
        "its plug-in (a plug-in that states a tree) does not build it, and the host's resolver has no text for it: the host is to hold the text in the resolver inside `WithPlugins` (`session::HeldTexts`), or the plug-in is to build the module"
    );
    assert!(resolve.wants_its_text("Sample.Open"));
}

/// What a host gets wrong when it registers a plug-in over a project, and what is said where the project lists a plug-in's
/// library and no plug-in is registered for it.
#[test]
fn a_root_that_the_project_does_not_list_is_refused() {
    let disk = OnDisk::new("listed");
    let project = || disk.project(&["app"]);
    let register = |root: &'static str| {
        let plugins = Plugins::new(vec![Stated::new(root, SAMPLE)]).expect("one");
        WithPlugins::new(Box::new(ProjectModules::new(project(), 0)), plugins).err()
    };
    assert_eq!(register("Sample"), None);
    let unlisted = register("Elsewhere").expect("refused");
    assert!(
        unlisted.contains("the project lists no library of that name"),
        "{unlisted}"
    );
    let files = register("base").expect("refused");
    assert!(
        files.contains("the project lists library `base` with the folder"),
        "{files}"
    );
    // (the files' resolver by itself)
    let app = project().library("app").expect("a library");
    let mut alone = ProjectModules::new(project(), app);
    let name = alone
        .resolve(None, "Sample.Base")
        .expect("`app` declares it");
    let why = alone.read(&name).expect_err("no plug-in");
    assert!(
        why.contains("the modules of library `Sample` are made by a plug-in, and none is registered for `Sample` here"),
        "{why}"
    );
    // a module of `app` may be spelled like the plug-in's root, as like any other library that `app` declares
    let alike = crate::project::ModuleRef {
        library: app,
        name: "Sample.Base".into(),
    };
    assert_eq!(project().usable_module(&alike), Ok(()));
    // no file is a module of such a library
    assert_eq!(project().module_of(std::path::Path::new("/X.antt")), None);
}

/// What is told of the refusal of an import that stopped a module: antt's words for what was found; the refusal as data; the report's key for it; and the lines as spelled
/// by a front end that writes only the kind and the whole path.
type Refused = (
    String,
    Option<crate::message::ImportRefused>,
    serde_json::Value,
    String,
);

fn refused(c: &LibraryChecked, name: &str) -> Refused {
    use crate::message::Part;
    let m = (c.module(name)).unwrap_or_else(|| panic!("{name} is reported"));
    let e = (m.stopped.as_ref()).unwrap_or_else(|| panic!("{name} stopped"));
    let data = e.message.found().iter().find_map(|part| match part {
        Part::ImportRefused(refused) => Some((**refused).clone()),
        _ => None,
    });
    let mut o = serde_json::json!({});
    crate::report::terms_json(&mut o, &e.message);
    let theirs = |part: &Part| match part {
        Part::ImportRefused(refused) => {
            let module = refused.why.module().unwrap_or_default();
            Some(format!("<{} {module}>", refused.why.name()))
        }
        _ => None,
    };
    assert_eq!(e.lines_spelling(0, &|_| None), e.lines(0), "{name}");
    (
        e.message.finding(),
        data,
        o["import_refused"].take(),
        e.lines_spelling(0, &theirs).join("\n"),
    )
}

/// The refusal of an import is a part of the message, as data: which kind of reason it has, with the paths whole. antt's words are what they were, the report
/// lists the data, and a front end spells the sentence its own way. Here: over modules in memory, beside the plug-in `P`.
#[test]
fn the_refusal_of_an_import_is_data() {
    use crate::message::{ImportRefused, StoppedBy, WhyNot};
    use serde_json::json;
    let said = checked_and_told(
        &[("P", P)],
        &[
            ("M2", "from P.Hid use t\n"),
            ("M5", "from P.Nope use t\n"),
            ("M4", "from P.Loose use t\n"),
            ("M6", "from P.A.Nope use syntax ⟦◌⟧\n"),
            ("M7", "pub from P.A use nothing\n"),
            ("M8", "from Q.M use syntax ⟦◌⟧\n"),
            ("M11", "from Q.M use syntax ⟦◌⟧\n\nt : Type 1\nt = ⟦ x ⟧\n"),
            ("M9", "from M2 use t\n"),
            ("M12", "from M9 use t\n"),
            ("C1", "from C2 use t\n"),
            ("C2", "from C1 use t\n"),
            ("L", "mod Hid\n"),
            ("L.Hid", T),
            ("M10", "from L.Hid use t\n"),
        ],
        &[
            "M2", "M5", "M4", "M6", "M7", "M8", "M11", "M9", "M12", "C1", "C2", "M10", "P.Passes",
        ],
        refused,
    );
    let s = str::to_string;
    let of = |written: &str, from: &str, why: WhyNot| {
        Some(ImportRefused {
            mounts: Default::default(),
            written: s(written),
            from: Some(s(from)),
            why,
        })
    };
    let private = format!(
        "module `P.Hid`: is private to `P` and the modules below it: to be named from `M2` {}",
        given("P")
    );
    // Holds row `k`'s bottom to the module `began` and to the error of row `its`.
    let bottom = |k: usize, began: &str, its: usize| {
        let Some(WhyNot::Stopped { bottom, .. }) = said[k].1.as_ref().map(|r| &r.why) else {
            panic!("no stopped import: {:?}", said[k])
        };
        assert_eq!(bottom.module(), began);
        assert_eq!(
            bottom.error().kind,
            crate::elab::error::ElabErrorKind::Scope
        );
        let its_own = said[its].1.clone().expect("it has the data");
        assert_eq!(
            bottom.error().message.found(),
            [crate::message::Part::ImportRefused(Box::new(its_own))]
        );
        std::sync::Arc::clone(bottom)
    };
    let rows = [
        // a child that the host gives and does not mark `pub`
        (
            private.clone(),
            of(
                "P.Hid",
                "M2",
                WhyNot::Private {
                    parent: s("P"),
                    child: s("Hid"),
                    named_from: Some(s("M2")),
