// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An item that no module which the file reaches passes on is written through a module of another library that does.

use super::modules::{Tree, opts};
use super::supposed_lines::{glued_with_lines, normal_with_lines};
use crate::artifact::Validity;
use crate::passes::{Row, Table, table};
use crate::plugin::{
    Bracket, BuiltModule, BuiltUse, Filling, Plugin, PluginModule, Plugins, Refusal, Scope,
    WithPlugins,
};
use crate::project::{Library, Project, Source};
use crate::session::entry::LeafForm;
use crate::session::{
    Cache, CheckOptions, CheckedFile, Child, ProjectModules, check_modules, passed_on_below,
};

const MARK: &str = "‹out of reach home.Up.A.P› x";

/// `user` mounts `face`, which mounts `mid` and `home`. `user.Main` imports `face.S` alone, which does not pass `P` on.
fn tree(tag: &str, more: &[(&str, &str)]) -> Tree {
    let mut files = vec![
        ("home/antt-project.json", r#"{"name": "home", "src": "."}"#),
        (
            "mid/antt-project.json",
            r#"{"name": "mid", "src": ".", "mounts": {"home": "../home"}}"#,
        ),
        (
            "face/antt-project.json",
            r#"{"name": "face", "src": ".", "mounts": {"home": "../home", "mid": "../mid"}}"#,
        ),
        (
            "antt-project.json",
            r#"{"name": "user", "src": "user", "mounts": {"face": "face"}}"#,
        ),
        (
            "home/Up/A.antt",
            "pub data T : Type 0 where\n  t0 : T\n\nunfoldable pub P : T → Type 0\nP x = T\n",
        ),
        ("home/B.antt", "pub data U : Type 0 where\n  t0 P : U\n"),
        ("mid/M.antt", "pub from home.Up.A use P\n"),
        (
            "face/S.antt",
            "pub from home.Up.A use T\nuse home.Up.A\n\nabbrev pub Q : T → Type 0\nQ x = A.P x\n\nabbrev pub z : T\nz = A.t0\n",
        ),
        ("user/Main.antt", ""),
    ];
    files.extend_from_slice(more);
    Tree::new(tag, &files)
}

/// A library that a plug-in makes, with one module, `F`, which has one line.
struct Host(&'static str, &'static str, LeafForm);

/// `user` depends on `up`, and each of these on the one before it, the first on `home`.
const HOSTS: [Host; 3] = [
    Host("low", "home.Up.A.P", LeafForm::Item),
    Host("next", "low.F.P", LeafForm::Item),
    Host("up", "next.F", LeafForm::Module),
];

impl Plugin for Host {
    fn root(&self) -> &str {
        self.0
    }
    fn describe(&self) -> String {
        "this test".into()
    }
    fn children(&self, name: &str) -> Option<Vec<Child>> {
        Some(Child::among([&*format!("{}.F", self.0)], name))
    }
    fn module(&self, name: &str) -> Result<PluginModule, String> {
        let line = BuiltUse::new(self.1, None, true, false, crate::span::Handle(0));
        let built = BuiltModule {
            uses: vec![line.of_form(self.2)],
            ..BuiltModule::default()
        };
        match name.ends_with(".F") {
            true => Ok(PluginModule::new(Some(built), Vec::new(), "")),
            false => Err("no such module".into()),
        }
    }
    fn build<'t>(
        &self,
        at: &Bracket<'_>,
        _: &mut Scope<'_, '_, 't>,
    ) -> Result<crate::build::Node, Refusal> {
        Err(Refusal::new(at.whole, "no syntax"))
    }
    fn format(
        &self,
        at: &Bracket<'_>,
        _: &mut crate::fmt::FmtScope<'_>,
    ) -> Result<String, Refusal> {
        Err(Refusal::new(at.whole, "no syntax"))
    }
    fn fill<'t>(
        &self,
        _: &str,
        _: Filling<'_, 't>,
        _: crate::names::NameTable<'_, 't>,
    ) -> Result<(), Refusal> {
        Ok(())
    }
}

/// What a check says of `u : (x : T) → ty` with the body `body`: the goal's last form with its lines, and the refusals. `tables`: the hosts whose tables the check is given.
fn said(tree: &Tree, text: (&str, &str), cache: bool, tables: &[&'static str]) -> String {
    said_and_stood(tree, text, cache, tables).0
}

/// `whole` as [`said`] has it: `P` by its last name, with the line that names the path.
fn short(whole: &str) -> String {
    match whole.strip_suffix(".P x") {
        Some(module) => format!("P x | from {module} use P"),
        None => whole.to_string(),
    }
}

/// And whether the module stood as judged. `ty` may begin with lines for the header.
fn said_and_stood(
    tree: &Tree,
    (ty, body): (&str, &str),
    cache: bool,
    tables: &[&'static str],
) -> (String, bool) {
    let line = ty
        .rsplit_once('\n')
        .filter(|it| it.0.starts_with("use ") || it.0.starts_with("from "));
    let (line, ty) = line.unwrap_or(("", ty));
    let main = format!("from face.S use T, Q, z\n{line}\n\npub u : (x : T) → {ty}\nu x = {body}\n");
    let at = tree.path("user/Main.antt");
    if std::fs::read_to_string(&at).unwrap() != main {
        std::fs::write(at, main).unwrap();
    }
    let (file, dir) = (tree.path("antt-project.json"), tree.path("cache"));
    let tables = tables.to_vec();
    antt_terms::with_large_stack(move |stack| {
        let mut project = Project::read(&file).expect("project file");
        let [user, mut below] = ["user", "home"].map(|it| project.library(it).expect("a library"));
        for host in HOSTS {
            project.libraries.push(Library {
                name: host.0.to_string(),
                source: Source::Plugin,
                deps: vec![std::mem::replace(&mut below, project.libraries.len())],
            });
        }
        project.libraries[user].deps.push(below);
        let plugins = HOSTS.map(|host| std::sync::Arc::new(host) as std::sync::Arc<dyn Plugin>);
        let plugins = Plugins::new(plugins.into()).expect("three roots");
        let files = Box::new(ProjectModules::new(project, user));
        let mut resolve = WithPlugins::new(files, plugins).expect("a resolver");
        let passes = (tables.iter())
            .map(|root| passed_on_below(root, &[root.to_string()], &mut resolve, &opts(stack)))
            .map(|rows| Table::Bytes(table(rows).into()))
            .collect();
        let opts = CheckOptions {
            passes,
            cache: cache.then_some(Cache { dir, threads: 0 }),
            allow_holes: true,
            // (so that a module may stand as judged)
            session_wanted: false,
            ..opts(stack)
        };
        let c = check_modules(&["Main".to_string()], &mut resolve, opts).expect("it opens");
        let main = c.module("user.Main").expect("the module");
        let (u, file) = (&main.decls[0], &main.checked_file);
        let goals =
            (u.goals.iter()).map(|g| normal_with_lines(g).unwrap_or_else(|| glued_with_lines(g)));
        let refusals = u.errors.iter().map(|e| e.words().into_owned());
        let line = (u.unfolding_help.iter()).filter_map(|help| help.line.clone());
        let refusals = refusals.chain(line.map(|line| format!(" LINE {line}")));
        let stood = matches!(file, CheckedFile::Held(Validity::StandsAsJudged));
        (goals.chain(refusals).collect(), stood)
    })
}

#[test]
fn an_item_is_written_through_a_module_that_the_file_does_not_reach() {
    const P: &str = "pub from home.Up.A use P\n";
    let below = |c| [("face/C.antt", c), ("face/C/In.antt", P)];
    let rows: &[(&[(&str, &str)], &str)] = &[
        (&[], MARK),
        (&[("face/C.antt", P)], "face.C.P x"),
        (&[("face/Far/C.antt", P), ("face/D.antt", P)], "face.D.P x"),
        (
            &[("face/C.antt", "pub from home.Up.A use P as R\n")],
            "face.C.R x",
        ),
        // its module, a module above that, and a module of a third library that passes it on
        (&[("face/C.antt", "pub use home.Up.A\n")], "face.C.A.P x"),
        (&[("face/C.antt", "pub use home.Up\n")], "face.C.Up.A.P x"),
        (&[("face/C.antt", "pub use mid.M\n")], "face.C.M.P x"),
        (&[("face/C.antt", "pub from mid.M use P\n")], "face.C.P x"),
        (&below("mod In\npub from In use *\n"), "face.C.P x"),
        (&below("mod In\npub from In use P\n"), "face.C.P x"),
        // a row that is not `pub`, a private module, and a name that means something else there
        (&[("face/C.antt", "from home.Up.A use P\n")], MARK),
        (&below("mod In\n"), MARK),
        (&below("mod In\nfrom In use *\n"), MARK),
        (
            &below("mod In\npub from In use *\n\npub P : Type 1\nP = Type 0\n"),
            MARK,
        ),
        (&[("face/C.antt", "pub from home.B use P\n")], MARK),
        (
            &[(
                "face/C.antt",
                "pub use home.Up.A\n\npub data A : Type 0 where\n  P : A\n",
            )],
            MARK,
        ),
        // lines that go round in a circle
        (
            &[
                (
                    "face/C.antt",
                    "pub from face.D use P\npub from face.D use *\n",
                ),
                (
                    "face/D.antt",
                    "pub from face.C use P\npub from face.C use *\n",
                ),
            ],
            MARK,
        ),
        // a line beside one that brings syntax from a module that no plug-in provides
        (
            &[(
                "face/C.antt",
                "from home.Prim use syntax ⟦◌⟧\npub from home.Prim use P\n",
            )],
            MARK,
        ),
        // such a module cannot be imported, nor can one that passes the item on from it
        (
            &[
                (
                    "face/C.antt",
                    "from Nobody.Syn use syntax ⟦◌⟧\npub from home.Up.A use P\n",
                ),
                ("face/D.antt", "pub from face.C use P\n"),
            ],
            MARK,
        ),
        // (a module of the file's own library may import the file)
        (
            &[
                ("face/C.antt", P),
                ("user/X.antt", "pub from face.C use P\nuse user.Main\n"),
            ],
            "face.C.P x",
        ),
    ];
    for (k, (more, shown)) in rows.iter().enumerate() {
        let tree = tree(&format!("afar-{k}"), more);
        let short = short(shown);
        assert_eq!(said(&tree, ("Q x", "?"), false, &[]), short, "{more:?}");
        if *shown != MARK {
            assert_eq!(said(&tree, (shown, "?"), false, &[]), short, "{more:?}");
        }
    }
    // (the run has a plug-in for `low`)
    let line = "from low.F use syntax ⟦◌⟧\npub from home.Up.A use P\n";
    let hosted = tree("afar-hosted", &[("face/C.antt", line)]);
    assert_eq!(said(&hosted, ("Q x", "?"), false, &[]), short("face.C.P x"));
}

/// A name that a line takes from a built-in module is left there, whichever library's lines lead to it.
#[test]
fn a_name_from_a_built_in_module_is_left_there() {
    for (line, module, item) in [
        ("pub from Prim use rw as x\n", "Prim", "rw"),
        ("pub from Prim.Axiom use lem as x\n", "Prim.Axiom", "lem"),
        (
            "pub from Prim.Native.Nat use ℕ as x\n",
            "Prim.Native.Nat",
            "ℕ",
        ),
        (
            "use Prim.Native.Nat\npub from Nat use ℕ as x\n",
            "Prim.Native.Nat",
            "ℕ",
        ),
    ] {
        let more = [
            ("face/C.antt", "pub from home.Up.A use P\n"),
            ("mid/N.antt", line),
            ("face/N.antt", "pub from mid.N use x\n"),
        ];
        let tree = tree("afar-built-in", &more);
        assert_eq!(said(&tree, ("Q x", "?"), false, &[]), short("face.C.P x"));
        let file = tree.path("antt-project.json");
        let rows = antt_terms::with_large_stack(move |stack| {
            let project = Project::read(&file).expect("project file");
            let face = project.library("face").expect("a library");
            let (through, mut files) = (["face", "mid"], ProjectModules::new(project, face));
            passed_on_below("face", &through.map(String::from), &mut files, &opts(stack))
        });
        let row = rows.iter().find(|row| row.holder == "face.N");
        let row = row.map(|row| (&*row.module, row.item.as_deref(), &*row.spelling));
        assert_eq!(row, Some((module, Some(item), "x")));
    }
}

/// Each module of a chain takes all below it by globs. Each is read once.
#[test]
fn a_chain_of_globs_is_read_once() {
    let path = |k: usize, by: &str| format!("face{by}C{}", format!("{by}D").repeat(k));
    let text = |k: usize| match k {
        40 => "pub from home.Up.A use P\n".to_string(),
        _ => (k + 1..=40).fold("mod D\n".to_string(), |text, below| {
            text + &format!("pub from {} use *\n", path(below, "."))
        }),
    };
    let files: Vec<_> = (0..=40)
        .map(|k| (path(k, "/") + ".antt", text(k)))
        .collect();
    let files: Vec<_> = files.iter().map(|(at, text)| (&**at, &**text)).collect();
    let tree = tree("afar-globs", &files);
    assert_eq!(said(&tree, ("Q x", "?"), false, &[]), short("face.C.P x"));
}

/// A constructor that shares its name where it is passed on is written behind its type.
#[test]
fn a_shared_name_is_no_way() {
    for (c, whole, shown) in [
        (
            "pub from home.Up.A use t0\n",
            "face.C.t0",
            "t0 | from face.C use t0",
        ),
        (
            "pub from home.Up.A use t0\npub from home.B use t0\n",
            "T.t0",
            "T.t0",
        ),
        (
            "pub from home.Up.A use t0\n\npub data V : Type 0 where\n  t0 : V\n",
            "T.t0",
            "T.t0",
        ),
    ] {
        let tree = tree("afar-shared", &[("face/C.antt", c)]);
        let goal = said(&tree, ("Path T x z", "?"), false, &[]);
        assert_eq!(goal, format!("Path T x {shown}"));
        let pasted = format!("Path T x {whole}");
        assert_eq!(said(&tree, (&pasted, "?"), false, &[]), goal);
    }
}

/// The way leads through the tables of three libraries, each made from its own lines alone. With one of them absent the mark stays.
#[test]
fn the_tables_of_a_hosts_libraries_are_read() {
    let tree = tree("afar-host", &[]);
    let with = |ty, tables| said(&tree, (ty, "?"), false, tables);
    assert_eq!(with("Q x", &["up", "low", "next"]), short("up.F.F.P x"));
    assert_eq!(with("up.F.F.P x", &[]), short("up.F.F.P x"));
    for tables in [&[][..], &["up", "next"], &["up", "low"], &["low", "next"]] {
        assert_eq!(with("Q x", tables), MARK);
    }
}

/// The tables come and go while the texts stay. Over the cache a goal and a refusal read as from scratch.
#[test]
fn the_cache_goes_by_the_tables() {
    for body in ["?", "x"] {
        let tree = tree("afar-host-cache", &[]);
        for tables in [&[][..], &["up", "low", "next"], &["up"]] {
            let fresh = said(&tree, ("Q x", body), false, tables);
            for _ in 0..3 {
                assert_eq!(said(&tree, ("Q x", body), true, tables), fresh);
            }
        }
    }
}

/// Each row is found among others, in bytes and in a stretch of a file, and a table of another form has none.
#[test]
fn a_table_is_searched_where_it_lies() {
    let row = |k: usize| Row {
        module: format!("lib.M{}", k / 3),
        item: (!k.is_multiple_of(3)).then(|| "◌+◌".to_string()),
        holder: format!("face.H{k}"),
        private_to: (!k.is_multiple_of(2)).then(|| "face".to_string()),
        unfoldable: k.is_multiple_of(5),
        gives_its_levels: k.is_multiple_of(4),
        spelling: "x".repeat(1 + k * k),
    };
    let bytes = table((0..60).rev().map(row));
    assert_eq!(bytes, table((0..60).chain(0..9).map(row)));
    let tree = Tree::new("afar-table", &[("t", "")]);
    let around = [b"lib.M0\t\ta\t\t\t\n", &bytes[..], b"lib.M9\t\ta\t\t\t\n"].concat();
    std::fs::write(tree.path("t"), around).unwrap();
    let (end, all) = (13 + bytes.len() as u64, Default::default());
    for it in [
        Table::InAFile(tree.path("t"), 13..end),
        Table::Bytes(bytes.into()),
    ] {
        assert_eq!(table(it.all()), table((0..60).map(row)));
        let tables = crate::passes::Tables::new(&[it], None);
        for m in 0..20 {
            let module = format!("lib.M{m}");
            assert_eq!(tables.rows_for((&module, None), "user", &all), [row(3 * m)]);
            let items = tables.rows_for((&module, Some("◌+◌")), "user", &all);
            assert!(items.len() == 2 && items.contains(&row(3 * m + 1)));
        }
        assert_eq!(tables.rows_for(("lib.M", None), "user", &all), []);
        assert_eq!(tables.rows_for(("lib.M9", Some("y")), "user", &all), []);
    }
    let others = [
        Table::InAFile(tree.path("t"), 0..end),
        Table::InAFile(tree.path("none"), 0..9),
    ];
    let tables = crate::passes::Tables::new(&others, None);
    assert_eq!(tables.rows_for(("lib.M3", None), "user", &all), []);
}

/// The module that passes the item on comes, changes and goes while the file stays. Over the cache a goal and a refusal read as from scratch.
#[test]
fn the_cache_keeps_no_way_that_has_gone() {
    for body in ["?", "x"] {
        let tree = tree("afar-cache", &[("face/C.antt", "")]);
        for (c, shown) in [
            ("", MARK),
            ("pub from home.Up.A use P\n", "from face.C use P"),
            ("pub from home.Up.A use P as R\n", "face.C.R x"),
            ("", MARK),
        ] {
            std::fs::write(tree.path("face/C.antt"), c).unwrap();
            let fresh = said(&tree, ("Q x", body), false, &[]);
            assert!(fresh.contains(shown), "{fresh}");
            for _ in 0..3 {
                assert_eq!(said(&tree, ("Q x", body), true, &[]), fresh);
            }
        }
    }
}

/// An alias of the module above an item gets another name, so the record of what printed the item is stale. The file of a module with a refusal is then what a check from nothing writes.
#[test]
fn a_stale_record_leaves_no_question_in_the_file() {
    let base = "from face.S use T\n\npub R : T → Type 0\nR x = T\n";
    let tree = tree("afar-stale", &[("face/K/Base.antt", base)]);
    let k = "mod Base\npub from face.K.Base use R\n";
    std::fs::write(tree.path("face/K.antt"), k).unwrap();
    let file = |alias: &str| {
        let ty = format!("from face.K use R\nuse face.K as {alias}\nR x");
        said(&tree, (&ty, "?\n\nbad : T\nbad = λ y. y"), true, &[]);
        let file = std::fs::read(tree.path("cache/user.Main.oantt")).unwrap();
        String::from_utf8_lossy(&file).into_owned()
    };
    let [_, warm] = ["A", "B"].map(file);
    std::fs::remove_dir_all(tree.path("cache")).unwrap();
    assert_eq!(warm, file("B"));
}

/// A module stands as judged over a way that a module which it reaches gives, and not over one from a file that it does not reach.
#[test]
fn only_a_way_from_afar_costs_a_visit() {
    const NEAR: &str = "pub from home.Up.A use T\npub use home.Up.A\n\nabbrev pub Q : T → Type 0\nQ x = A.P x\n\nabbrev pub z : T\nz = A.t0\n";
    for (file, shown, stands) in [
        (("face/S.antt", NEAR), "face.S.A.P x", true),
        (
            ("face/C.antt", "pub use home.Up.A\n"),
            "face.C.A.P x",
            false,
        ),
    ] {
        let tree = tree("afar-stands", &[file]);
        let runs = [(); 3].map(|()| said_and_stood(&tree, ("Q x", "?"), true, &[]));
        assert_eq!(runs[2], (short(shown), stands));
    }
}
