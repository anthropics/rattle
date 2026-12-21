// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A module that a plug-in hands over as data can have `use` lines ([`BuiltModule::uses`], [`UseLine`]), and a reader of the module
//! cannot tell it from a text with those lines. So the tests here hold TWINS against each other: `U.AsText`, a text, and
//! `U.AsData`, a module that is filled, whose lines are made from one list.

use super::nm;
use crate::build::{Level, Lhs, Node};
use crate::fmt::FmtScope;
use crate::hash::Map;
use crate::plugin::{
    Bracket, BuiltModule, Filling, Plugin, PluginModule, Plugins, Refusal, Scope, WithPlugins,
};
use crate::scope::ModuleExports;
use crate::session::entry::{Entry, ImportLine, LeafForm, UseLine};
use crate::session::{
    Cache, CheckOptions, Child, LibraryChecked, MemoryModules, ModuleOrigin, check_modules,
};
use crate::span::Span;
use std::sync::Arc;

/// `[unfoldable] [pub] use module.{name [as rename]}`, or with an empty `name` the module itself.
fn line(marks: &str, module: &str, name: &str, rename: &str) -> UseLine {
    UseLine {
        applied: Default::default(),
        path: match name {
            "" => module.to_string(),
            _ => format!("{module}.{name}"),
        },
        rename: (!rename.is_empty()).then(|| nm(rename)),
        public: marks.contains("pub"),
        unfoldable: marks.contains("unfoldable"),
        at: Span::default(),
        // (what its twin's form says. `U.M` has a child `Lemma`, and passes `U.Sub` on as `Inner`)
        form: Some(match name {
            "" | "Lemma" | "Inner" => LeafForm::Module,
            _ => LeafForm::Item,
        }),
    }
}

/// The line as a text writes it: a module's path behind `use`, an item's last name in a list.
fn written(u: &UseLine) -> String {
    let marks = format!(
        "{}{}",
        if u.unfoldable { "unfoldable " } else { "" },
        if u.public { "pub " } else { "" }
    );
    let rename = (u.rename.as_ref()).map_or(String::new(), |y| format!(" as {y}"));
    match u.path.rsplit_once('.') {
        Some((before, last)) if u.form == Some(LeafForm::Item) => {
            format!("{marks}from {before} use {last}{rename}\n")
        }
        _ => format!("{marks}use {}{rename}\n", u.path),
    }
}

const M: &str = "pub use U.Sub as Inner\n\npub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ninfixl 6 ◌+◌\nabbrev pub ◌+◌ : ℕ → ℕ → ℕ\nzero + n = n\nsuc m + n = suc (m + n)\n\npub x : Type 1\nx = Type 0\n\nunfoldable pub wide : Type 1\nwide = Type 0\n\nhid : Type 1\nhid = Type 0\n";

/// The plug-in of the root `U`. Beside the twins it has `U.M`, the source of most lines; `U.Sub`, which `U.M` passes on as
/// `Inner`; `U.Other` and `U.Priv`; `U.Again`, which is filled and passes on what `U.AsData` passes on; and `U.Cites`, which is filled, states
/// `U.Again` alone, and cites `x`.
#[derive(Clone)]
struct Twins {
    lines: Vec<UseLine>,
    /// the text of `U.M`
    m: String,
    /// the text of `U.Sub`
    sub: String,
    /// whether `U.Priv` is `pub`
    priv_is_pub: bool,
    /// a child that each twin has
    kid: Option<&'static str>,
    /// each twin declares `x` below its lines
    declares: bool,
}

impl Twins {
    fn of(lines: Vec<UseLine>) -> Twins {
        Twins {
            lines,
            m: M.to_string(),
            sub: S.to_string(),
            priv_is_pub: false,
            kid: None,
            declares: false,
        }
    }
}

const X: &str = "x : Type 1\nx = Type 0\n";
const S: &str = "pub s : Type 1\ns = Type 0\n";

impl Plugin for Twins {
    fn root(&self) -> &str {
        "U"
    }
    fn describe(&self) -> String {
        "a plug-in with a text and a filled module of the same lines".into()
    }
    fn children(&self, name: &str) -> Option<Vec<Child>> {
        let child = |name: &str, public: bool| Child {
            name: name.to_string(),
            public,
        };
        Some(match name {
            "U" => [
                "M", "Sub", "Other", "AsText", "AsData", "Again", "Cites", "Walks", "Holds", "Both",
            ]
            .map(|c| child(c, true))
            .into_iter()
            .chain([child("Priv", self.priv_is_pub)])
            .collect(),
            "U.M" => vec![child("Lemma", true)],
            "U.AsText" | "U.AsData" => self.kid.iter().map(|k| child(k, true)).collect(),
            _ => Vec::new(),
        })
    }
    fn module(&self, name: &str) -> Result<PluginModule, String> {
        let built = |text: &str, imports: &[&str], uses: Vec<UseLine>| {
            Some(BuiltModule {
                stretches: vec![crate::plugin::Stretch::at_the_margin(
                    text,
                    crate::span::Handle(0),
                )],
                uses: uses.into_iter().map(super::stated_use).collect(),
                imports: (imports.iter())
                    .map(|module| crate::plugin::BuiltImport {
                        module: module.to_string(),
                        at: crate::span::Handle(1).into(),
                    })
                    .collect(),
                ..BuiltModule::default()
            })
        };
        let module = match name {
            // (texts: [`Twins::texts`])
            "U.M" | "U.Sub" => None,
            // (each brings `U.Sub`; the first goes through its own table, and so through that of `U.Sub`)
            "U.Walks" | "U.Holds" => built("w", &[], vec![line("", "U.Sub", "", "B")]),
            // (it states the module that a line of it passes on)
            "U.Both" => built("", &["U.Priv"], vec![line("pub", "U.Priv", "", "P")]),
            "U.Other" | "U.Priv" | "U.M.Lemma" => None,
            "U.AsText" => None,
            "U.AsData" => built(
                if self.declares { "x" } else { "" },
                &[],
                self.lines.clone(),
            ),
            "U.Again" => built("", &[], vec![line("pub", "U.AsData", "x", "")]),
            "U.Cites" => built("c", &["U.Again"], Vec::new()),
            _ if self.kid.is_some_and(|k| name.ends_with(&format!(".{k}"))) => None,
            _ => return Err(format!("no module `{name}`")),
        };
        Ok(PluginModule {
            built: module,
            // (a module may state syntax though all its rows are passed on)
            syntax: match name {
                "U.AsData" => vec!["⟦◌⟧".into()],
                _ => Vec::new(),
            },
            identity: String::new(),
            keeps_its_imports: false,
        })
    }
    fn build(&self, at: &Bracket<'_>, cx: &mut Scope<'_, '_, '_>) -> Result<Node, Refusal> {
        cx.term(at.body)
    }
    fn format(&self, at: &Bracket<'_>, _: &mut FmtScope<'_>) -> Result<String, Refusal> {
        Ok(at.text().into())
    }
    fn fill<'t>(
        &self,
        name: &str,
        mut m: Filling<'_, 't>,
        mut names: crate::names::NameTable<'_, 't>,
    ) -> Result<(), Refusal> {
        if m.written(0).is_empty() {
            return Ok(());
        }
        // `c : Type 1`, `c = x`, with `x` by its id; or `x : Type 1`, `x = Type 0`
        let at = Span::new(0, 1);
        if name == "U.Walks" {
            let own = m.exports();
            assert!(own.modules.iter().any(|row| !row.table.names.is_empty()));
        }
        let mut g = m.builder().group(&[], &[]);
        let body = match name {
            "U.Cites" => g.global(m.named("U.Again", &nm("x"))[0].global, at),
            _ => g.universe(Level::num(0), at),
        };
        let ty = g.universe(Level::num(1), at);
        let f = names.name(&nm(m.written(0)), at)?;
        g.clause(Lhs::Alias, body, Vec::new(), names.span(f));
        m.submit(&names, &g.function(f, ty).expect("closes"));
        Ok(())
    }
}

impl Twins {
    /// The texts of the modules that it has and does not build, which the resolver behind it has.
    fn texts(&self) -> Vec<(String, String)> {
        let header: String = self.lines.iter().map(written).collect();
        let below = if self.declares { X } else { "" };
        let mut texts = vec![
            ("U.M".to_string(), self.m.clone()),
            ("U.Sub".to_string(), self.sub.clone()),
            ("U.AsText".to_string(), format!("{header}\n{below}")),
        ];
        texts.extend(
            ["U.Other", "U.Priv", "U.M.Lemma"].map(|name| (name.to_string(), S.to_string())),
        );
        let kids =
            (self.kid.iter()).flat_map(|k| ["U.AsText", "U.AsData"].map(|p| format!("{p}.{k}")));
        texts.extend(kids.map(|name| (name, String::new())));
        texts
    }
}

fn resolver(twins: &Twins, files: &[(&str, &str)]) -> WithPlugins<'static> {
    resolver_over(twins, files, |texts| Box::new(texts))
}

/// [`resolver`], with what `inner` makes of the texts behind the plug-in.
fn resolver_over(
    twins: &Twins,
    files: &[(&str, &str)],
    inner: impl FnOnce(MemoryModules) -> Box<crate::session::Resolve<'static>>,
) -> WithPlugins<'static> {
    let plugins = Plugins::new(vec![Arc::new(twins.clone())]).expect("one");
    let files = (files.iter().copied()).chain([("L", "pub z : Type 1\nz = Type 0\n")]);
    let files = files.map(|(n, s)| (n.to_string(), s.to_string()));
    let texts = MemoryModules(Map::from_iter(files.chain(twins.texts())));
    WithPlugins::new(inner(texts), plugins).expect("each root is a library")
}

/// What is wrong with the module `name` of `c`: what stopped it, or else the first error of a declaration of it. Empty: nothing.
fn wrong(c: &LibraryChecked, name: &str) -> String {
    let m = (c.module(name)).unwrap_or_else(|| panic!("{name} is reported"));
    let of_a_declaration = || m.decls.iter().flat_map(|d| &d.errors).next();
    (m.stopped.as_ref().or_else(of_a_declaration)).map_or(String::new(), |e| e.message.finding())
}

/// All that a table says, with the module's own name left out.
fn said(t: &ModuleExports) -> String {
    let modules: Vec<_> = (t.modules.iter())
        .map(|row| {
            (
                &row.spelling,
                &row.table.module,
                row.table.whole,
                row.public,
            )
        })
        .collect();
    let ids = |set: &crate::hash::Set<crate::ast::GlobalId>| -> Vec<u32> {
        set.sorted().map(|g| g.0).collect()
    };
    format!(
        "whole {}\nnames {:#?}\nmodules {modules:?}\nhidden {:?}\nsealed {:?}\nnamespaces {:?}",
        t.whole,
        &t.names[..],
        t.hidden.iter().collect::<Vec<_>>(),
        ids(&t.sealed),
        ids(&t.namespaces)
    )
}

/// The lines of the tests that are accepted: a definition that stays shut, the same under another name, one that is passed on with the
/// right to unfold it, a type with a constructor, an operator, a private row, a module under another name, a type under that same name, an item that is a module, a
/// constructor by its type, a name through a module that is passed on, and three more that say what they are.
fn good() -> Vec<UseLine> {
    vec![
        line("pub", "U.M", "x", ""),
        line("pub", "U.M", "x", "y"),
        line("unfoldable pub", "U.M", "wide", ""),
        line("pub", "U.M", "ℕ", ""),
        line("pub", "U.M", "zero", ""),
        line("pub", "U.M", "◌+◌", ""),
        line("", "U.M", "suc", ""),
        line("pub", "U.Other", "", "S"),
        // (an item under the name of that module: the two share it)
        line("pub", "U.M", "ℕ", "S"),
        line("pub", "U.M", "Inner", "I"),
        line("pub", "U.M", "ℕ.suc", "next"),
        line("pub", "U.M", "Inner.s", ""),
        // (a child of the source, which is no row of its table: the whole path is the module)
        line("pub", "U.M", "Lemma", ""),
        // (out of a module that is private to `U`, below which the twins stand)
        line("pub", "U.Priv", "s", "kept"),
        // (out of another library)
        line("pub", "L", "z", ""),
    ]
}

/// The two tables say the same, row for row and in the same order: as any module sees them, and as a module below sees them.
#[test]
fn the_table_of_a_filled_module_is_that_of_a_text_with_its_lines() {
    antt_terms::with_large_stack(|stack| {
        let dir =
            std::env::temp_dir().join(format!("antt-plugin-uses-table-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let views = |host: [&str; 2]| {
            let found = ["U.AsText", "U.AsData"].map(|module| {
                let at = Span::default();
                let module = module.to_string();
                ImportLine { module, at }
            });
            let mut tables = Vec::new();
            // (one session for each host, and both twins in each: so the ids are the same)
            for host in host {
                let mut resolve = resolver(&Twins::of(good()), &[]);
                let cache = Some(Cache {
                    dir: dir.clone(),
                    threads: 0,
                });
                let opts = CheckOptions {
                    cache,
                    ..CheckOptions::on(stack)
                };
                let opened = Entry::open(host, &found, &mut resolve, opts);
                let opened = opened.unwrap_or_else(|_| panic!("the session opens"));
                let table = |module: &str| {
                    let found = opened.import(module).expect("a line");
                    said(
                        found
                            .as_ref()
                            .unwrap_or_else(|why| panic!("{module}: {why}")),
                    )
                };
                tables.push((table("U.AsText"), table("U.AsData")));
            }
            tables
        };
        // (the first session makes the checked files, and the later ones load them)
        let [outside, loaded] = &views(["Host", "Host"])[..] else {
            unreachable!("two hosts")
        };
        assert_eq!(outside.0, outside.1);
        assert_eq!(loaded.0, loaded.1);
        assert!(
            outside.0.starts_with("whole false") && outside.0.contains("\"next\""),
            "{}",
            outside.0
        );
        assert!(!outside.0.contains("spelling: \"suc\""), "{}", outside.0);
        // (each from below itself)
        let below = views(["U.AsText.Below", "U.AsData.Below"]);
        assert_eq!(below[0].0, below[1].1);
        assert!(
            below[0].0.starts_with("whole true") && below[0].0.contains("spelling: \"suc\""),
            "{}",
            below[0].0
        );
        let _ = std::fs::remove_dir_all(&dir);
    });
}

/// [`print_modules`] gives the print of a module that a plug-in fills. It begins with the header, a line for each leaf, and each path
/// stands for what the leaf brought. A module that is a text has no print. The named module is filled though its checked file holds,
/// and that file is left as it is: so a text that imports the module is loaded in the same call, and the module itself by a check afterward.
#[test]
fn a_filled_module_is_printed_when_it_is_asked_for() {
    use crate::print::Stands;
    use crate::session::print_modules;
    antt_terms::with_large_stack(|stack| {
        let dir = std::env::temp_dir().join(format!("antt-print-modules-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let cache = Cache {
            dir: dir.clone(),
            threads: 0,
        };
        let opts = || CheckOptions {
            cache: Some(cache.clone()),
            ..CheckOptions::on(stack)
        };
        let twins = Twins {
            declares: true,
            ..Twins::of(vec![
                line("pub", "U.M", "ℕ", ""),
                line("", "U.Other", "", "S"),
            ])
        };
        let roots = ["U.AsData", "U.AsText", "Above"].map(str::to_string);
        let files = [(
            "Above",
            "from U.AsData use x\n\nabove : Type 1\nabove = x\n",
        )];
        let loaded = |c: &LibraryChecked, module: &str| {
            let origin = &c.module(module).expect("reported").origin;
            matches!(origin, ModuleOrigin::Artifact { .. })
        };
        let c = check_modules(&roots, &mut resolver(&twins, &files), opts()).expect("it opens");
        assert_eq!(
            (
                wrong(&c, "U.AsData"),
                wrong(&c, "Above"),
                loaded(&c, "U.AsData")
            ),
            Default::default()
        );
        let file = || {
            let path = cache.path_of("U.AsData");
            let written = std::fs::metadata(&path).and_then(|m| m.modified());
            let pack = std::fs::read(cache.records_path_of("U.AsData")).expect("it has a pack");
            (
                std::fs::read(&path).expect("cached"),
                written.expect("a time"),
                pack,
            )
        };
        let before = file();
        let printed =
            print_modules(&roots, &mut resolver(&twins, &files), opts()).expect("it opens");
        assert_eq!(wrong(&printed.checked, "U.AsData"), "");
        assert!(!loaded(&printed.checked, "U.AsData"), "it was filled");
        assert!(
            loaded(&printed.checked, "Above"),
            "its importer's file holds"
        );
        let [(name, print)] = &printed.prints[..] else {
            panic!("one of the three is filled: {:?}", printed.prints);
        };
        assert_eq!(name, "U.AsData");
        // (the print writes an item in a list, and a module by its path)
        assert_eq!(
            print.text,
            "pub from U.M use ℕ\nuse U.Other as S\n\nabbrev pub x : Type 1\nx = Type 0\n"
        );
        let stands: Vec<_> = (print.places.iter())
            .map(|p| {
                (
                    &print.text[p.at.start as usize..p.at.end as usize],
                    &p.stands,
                )
            })
            .collect();
        let (nat, other) = (
            Stands::Global("U.M.ℕ".into()),
            Stands::Module("U.Other".into()),
        );
        assert_eq!(
            stands[..3],
            [("ℕ", &nat), ("U.Other", &other), ("S", &other)]
        );
        assert!(
            file() == before,
            "its checked file and its record pack are left as they were"
        );
        let c = check_modules(&roots, &mut resolver(&twins, &files), opts()).expect("it opens");
        assert!(loaded(&c, "U.AsData"), "and still holds");
        // With its record pack gone, a print saves one, and the next print installs from it.
        std::fs::remove_file(cache.records_path_of("U.AsData")).expect("removed");
        for installed in [false, true] {
            let printed =
                print_modules(&roots, &mut resolver(&twins, &files), opts()).expect("it opens");
            let filled = printed.checked.module("U.AsData").expect("reported");
            assert_eq!(filled.decls.iter().all(|d| d.reused), installed);
            assert_eq!(printed.prints[0].1.text, print.text);
        }
        // With the named module's file gone, its importer is checked from source. Nothing is written for either: the importer's
        // file may serve the next check, which writes the module's file again.
        let above = || std::fs::read(cache.path_of("Above")).expect("cached");
        let kept = above();
        std::fs::remove_file(cache.path_of("U.AsData")).expect("removed");
        let printed =
            print_modules(&roots, &mut resolver(&twins, &files), opts()).expect("it opens");
        assert_eq!(
            (wrong(&printed.checked, "Above"), printed.prints.len()),
            (String::new(), 1)
        );
        assert!(!loaded(&printed.checked, "Above"));
        assert!(above() == kept, "no marker goes over the importer's file");
        assert!(!cache.path_of("U.AsData").exists());
        let c = check_modules(&roots, &mut resolver(&twins, &files), opts()).expect("it opens");
        assert!(loaded(&c, "Above"), "which the next check finds good");
        let _ = std::fs::remove_dir_all(&dir);
        // a line of the header that is refused: the print is the header and a line that says so, and the report says what stopped the module
        let broken = Twins::of(vec![line("", "U.Nowhere", "", "")]);
        let names = ["U.AsData".to_string(), "U.NoSuch".to_string()];
        let printed = print_modules(&names, &mut resolver(&broken, &[]), CheckOptions::on(stack));
        let printed = printed.expect("it opens");
        assert!(!wrong(&printed.checked, "U.AsData").is_empty());
        let [(name, print)] = &printed.prints[..] else {
            panic!(
                "a name that is no module has no print: {:?}",
                printed.prints
            );
        };
        let stopped =
            "-- the module stopped here, and this print with it: the module's report says why";
        assert_eq!(
            (name.as_str(), &print.text, print.incomplete),
            ("U.AsData", &format!("use U.Nowhere\n\n{stopped}\n"), true)
        );
        assert!(!wrong(&printed.checked, "U.NoSuch").is_empty());
    });
}

/// A module that states an import and cites, by its id, what that import passes on: the print has a line of its own for the stated import, and writes
/// the item through it.
#[test]
fn what_a_filled_module_cites_is_written_through_the_import_that_it_states() {
    use crate::session::print_modules;
    antt_terms::with_large_stack(|stack| {
        let twins = Twins::of(vec![line("pub", "U.M", "x", "")]);
        let names = ["U.Cites".to_string()];
        let printed = print_modules(&names, &mut resolver(&twins, &[]), CheckOptions::on(stack));
        let printed = printed.expect("it opens");
        assert_eq!(wrong(&printed.checked, "U.Cites"), "");
        assert_eq!(
            printed.prints[0].1.text,
            "-- the `use` lines below are this print's own: the module states none of them\nuse U.Again\n\nabbrev pub c : Type 1\nc = Again.x\n"
        );
    });
}

/// The prints of the modules that the plug-in fills read back. Served as texts in the places of the built modules
/// ([`crate::session::BuiltAsTexts`]), they give each declaration, their own and an importer's, the status and the kernel's hashes
/// that it has in a plain check. A text that says something else does not, so the comparison can fail.
#[test]
fn the_prints_of_the_filled_modules_read_back_to_the_same_kernel_hashes() {
    use crate::session::{Below, BuiltAsTexts, Kept, ModuleText, Modules, print_modules};
    use std::collections::BTreeMap;
    /// Texts in memory, and what has been seen through this resolver: a host's resolver over files keeps that too.
    struct Keeping(MemoryModules, Kept);
    impl Modules for Keeping {
        fn names_are_fixed(&self) -> bool {
            true
        }
        fn read(&mut self, name: &str) -> Result<ModuleText, String> {
            self.0.read(name)
        }
        fn children_given(&mut self, name: &str) -> Option<Vec<Child>> {
            self.0.children_given(name)
        }
        fn kept(&mut self) -> Option<&mut Kept> {
            Some(&mut self.1)
        }
    }
    antt_terms::with_large_stack(|stack| {
        // (a child, so that a print has a `mod` line; `U.Both` passes `U.Priv` on)
        let twins = Twins {
            declares: true,
            kid: Some("Kid"),
            priv_is_pub: true,
            ..Twins::of(vec![
                line("pub", "U.M", "ℕ", ""),
                line("", "U.Other", "", "S"),
            ])
        };
        // (in the order of their names)
        let filled = [
            "U.Again", "U.AsData", "U.Both", "U.Cites", "U.Holds", "U.Walks",
        ];
        let roots: Vec<String> = (filled.iter().chain(&["U.AsText", "Above"]))
            .map(|name| name.to_string())
            .collect();
        let files = [(
            "Above",
            "from U.Again use x\nfrom U.Holds use w\n\nabove : Type 1\nabove = x\n\nbeside : Type 1\nbeside = w\n",
        )];
        let opts = || CheckOptions::on(stack);
        // What a check says: a line for each module, what is wrong with it, and one for each declaration, its status and what the
        // kernel holds for it.
        type Lines = BTreeMap<String, String>;
        let held = |c: &LibraryChecked| -> Lines {
            let mut lines = Lines::new();
            for (m, views) in (c.modules.iter()).zip(crate::report::library_kernel_views(c)) {
                lines.insert(m.name.clone(), wrong(c, &m.name));
                for (d, view) in m.decls.iter().zip(views) {
                    let said = format!("{:?} {view:?}", d.status);
                    lines.insert(format!("{} {}", m.name, d.name), said);
                }
            }
            lines
        };
        // the lines that the two do not share, each as the one has it and as the other has it
        let unlike = |a: &Lines, b: &Lines| -> Vec<String> {
            let keys: std::collections::BTreeSet<&String> = a.keys().chain(b.keys()).collect();
            (keys.into_iter())
                .filter(|key| a.get(*key) != b.get(*key))
                .map(|key| format!("{key}: {:?} | {:?}", a.get(key), b.get(key)))
                .collect()
        };
        // whether its plug-in filled each of `filled`
        let built = |c: &LibraryChecked| {
            filled.map(|name| {
                let supplied = c.module(name).and_then(|m| m.plugin.as_ref());
                let supplied = supplied.unwrap_or_else(|| panic!("{name} is its plug-in's"));
                supplied.built.is_some()
            })
        };
        let plain = check_modules(&roots, &mut resolver(&twins, &files), opts()).expect("it opens");
        let faults: Vec<String> = roots.iter().map(|name| wrong(&plain, name)).collect();
        assert!(plain.accepted(), "{faults:#?}");
        assert_eq!(built(&plain), [true; 6]);
        let plain = held(&plain);

        // As a host measures it: through one resolver, and beside a check that has a cache. The prints are made, and then read back,
        // over a cache directory of their own with the check's below it. So the check that follows finds its directory as it was,
        // and loads nothing that they wrote.
        let dir = std::env::temp_dir().join(format!("antt-built-as-texts-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let (of_the_check, aside) = (dir.join("check"), dir.join("aside"));
        std::fs::create_dir_all(&of_the_check).expect("made");
        let over = |dir: &std::path::Path, cache_below: Vec<Below>| CheckOptions {
            cache: Some(Cache {
                dir: dir.to_path_buf(),
                threads: 0,
            }),
            cache_below,
            ..opts()
        };
        let beside = || {
            let below = Below {
                dir: of_the_check.clone(),
                modules: Default::default(),
                under: vec![String::new()],
                archive: None,
            };
            over(&aside, vec![below])
        };
        let entries = |dir: &std::path::Path| std::fs::read_dir(dir).map_or(0, Iterator::count);
        let keeping = |texts| Box::new(Keeping(texts, Kept::default())) as Box<dyn Modules>;
        let mut resolve: Box<dyn Modules> = Box::new(resolver_over(&twins, &files, keeping));
        let printed = print_modules(&roots, &mut *resolve, beside()).expect("it opens");
        let prints: BTreeMap<String, String> = (printed.prints.into_iter())
            .map(|(name, print)| (name, print.text))
            .collect();
        assert_eq!(prints.keys().collect::<Vec<_>>(), filled);
        assert!(
            prints["U.AsData"].contains("mod Kid\n"),
            "{}",
            prints["U.AsData"]
        );
        // (what the printing wrote for the texts among the roots would be loaded, and a loaded module has no declarations' reports)
        assert!(entries(&aside) > 0);
        std::fs::remove_dir_all(&aside).expect("removed");
        let mut resolve = BuiltAsTexts::new(resolve, prints.clone());
        let c = check_modules(&roots, &mut resolve, beside()).expect("it opens");
        assert_eq!(unlike(&held(&c), &plain), [""; 0], "{prints:#?}");
        assert_eq!(built(&c), [false; 6]);
        assert_eq!(resolve.served().collect::<Vec<_>>(), filled);
        assert_eq!(entries(&of_the_check), 0);
        let mut resolve = resolve.into_inner();
        let c = check_modules(&roots, &mut *resolve, over(&of_the_check, Vec::new()));
        let c = c.expect("it opens");
        assert_eq!(unlike(&held(&c), &plain), [""; 0]);
        assert_eq!(built(&c), [true; 6]);
        let _ = std::fs::remove_dir_all(&dir);

        // a text that says something else
        let mut other = prints;
        let text = other.get_mut("U.AsData").expect("printed");
        *text = text.replace("x = Type 0\n", "x = Type 0 → Type 0\n");
        let mut resolve = BuiltAsTexts::new(Box::new(resolver(&twins, &files)), other);
        let c = check_modules(&roots, &mut resolve, opts()).expect("it opens");
        let moved = unlike(&held(&c), &plain);
        assert!(
            moved.iter().any(|l| l.starts_with("U.AsData x: ")),
            "{moved:#?}"
        );
        // with no texts it is the resolver inside
        let none = [] as [(String, String); 0];
        let mut resolve = BuiltAsTexts::new(Box::new(resolver(&twins, &files)), none);
        let c = check_modules(&roots, &mut resolve, opts()).expect("it opens");
        assert_eq!(unlike(&held(&c), &plain), [""; 0]);
        assert_eq!((built(&c), resolve.served().count()), ([true; 6], 0));
    });
}

/// An importer reads the same through either: names, a module, a shut definition and one that may be unfolded. And the reading of the
/// lines led to the same modules, in the same way.
#[test]
fn an_importer_cannot_tell_the_two_apart() {
    let using = |twin: &str| {
        format!(
            "from {twin} use x, y, wide, ℕ, zero, next, ◌+◌, s, kept, z\nfrom {twin}.S use s as s2\nuse {twin}.I as J\nfrom {twin}.Lemma use s as s3\n\n\
             a : ℕ\na = next zero + zero\n\nb : Type 1\nunfolding wide\nb = wide\n\nc : Type 1\nc = J.s\n"
        )
    };
    let shut = |twin: &str| format!("from {twin} use x\n\nb : Type 1\nunfolding x\nb = x\n");
    let private = |twin: &str| format!("from {twin} use suc\n");
    let texts = ["U.AsText", "U.AsData"].map(|t| [using(t), shut(t), private(t)]);
    antt_terms::with_large_stack(move |stack| {
        let names = ["T0", "T1", "T2", "D0", "D1", "D2"];
        let files: Vec<(&str, &str)> = (names.iter().copied())
            .zip(texts.iter().flatten().map(String::as_str))
            .collect();
        let mut resolve = resolver(&Twins::of(good()), &files);
        let roots: Vec<String> = names.iter().map(|n| n.to_string()).collect();
        let c = check_modules(&roots, &mut resolve, CheckOptions::on(stack)).expect("it opens");
        assert_eq!(
            (wrong(&c, "T0"), wrong(&c, "D0")),
            (String::new(), String::new())
        );
        for (text, data) in [("T1", "D1"), ("T2", "D2")] {
            let (text, data) = (wrong(&c, text), wrong(&c, data));
            assert!(!text.is_empty());
            assert_eq!(text.replace("U.AsText", "U.AsData"), data);
        }
        let walked = |module: &str| -> Vec<_> {
            let m = c.module(module).expect("reported");
            m.walked
                .iter()
                .map(|w| (w.module.to_string(), w.by))
                .collect()
        };
        assert_eq!(walked("U.AsText"), walked("U.AsData"));
        assert!(
            walked("U.AsData").iter().any(|(m, _)| m == "U.Sub"),
            "{:?}",
            walked("U.AsData")
        );
    });
}

/// What a text's line is refused for, a line given as data is refused for, in the same words.
#[test]
fn a_line_given_as_data_is_refused_in_a_texts_words() {
    fn kid(twins: Twins) -> Twins {
        Twins {
            kid: Some("x"),
            ..twins
        }
    }
    fn declares(twins: Twins) -> Twins {
        Twins {
            declares: true,
            ..twins
        }
    }
    let same = |twins: Twins| twins;
    type Change = fn(Twins) -> Twins;
    let cases: Vec<(Vec<UseLine>, Change, &str)> = vec![
        (vec![line("pub", "U.M", "hid", "")], same, "is private to"),
        (vec![line("pub", "U.M", "nope", "")], same, "has no `nope`"),
        (
            vec![line("unfoldable pub", "U.M", "x", "")],
            same,
            "cannot be unfolded from here",
        ),
        (
            vec![line("unfoldable pub", "U.Sub", "", "")],
            same,
            "only a definition has a body to unfold",
        ),
        // (the twins stand below `U`, so they may name `U.Priv`, and may not pass it on)
        (
            vec![line("pub", "U.Priv", "", "P")],
            same,
            "so `pub use` cannot pass it on",
        ),
        (
            vec![line("", "U.M", "suc", ""), line("pub", "U.AsData", "", "")],
            same,
            "",
        ),
        (
            vec![line("pub", "U.M", "x", ""), line("pub", "U.M", "wide", "x")],
            same,
            "is already brought in and names something else",
        ),
        (
            vec![line("pub", "U.M", "x", "")],
            kid,
            "it has a child module of that name",
        ),
        (
            vec![line("pub", "U.M", "x", "")],
            declares,
            "a `use` line brings it",
        ),
        (
            vec![line("pub", "U.Sub", "", "x")],
            declares,
            "a `use` line brings a module under it",
        ),
        // (with no line at all: a declaration that is spelled like a child)
        (
            Vec::new(),
            |twins| kid(declares(twins)),
            "the library has a child module of that name",
        ),
    ];
    for (lines, change, holds) in cases {
        // (one case is for the data alone: a text is told by the loader. A rename that is no name cannot be given as data: its type is a name's)
        let for_both = !holds.is_empty();
        let twins = change(Twins::of(lines.clone()));
        let (text, data) = antt_terms::with_large_stack(move |stack| {
            let mut resolve = resolver(&twins, &[]);
            let roots = ["U.AsText".to_string(), "U.AsData".to_string()];
            let c = check_modules(&roots, &mut resolve, CheckOptions::on(stack)).expect("it opens");
            (wrong(&c, "U.AsText"), wrong(&c, "U.AsData"))
        });
        assert!(!data.is_empty(), "{lines:?}");
        if for_both {
            assert!(data.contains(holds), "{lines:?}: {data}");
            assert_eq!(text.replace("U.AsText", "U.AsData"), data, "{lines:?}");
        }
    }
}

/// A name goes on through a second filled module, and a third may cite it with the second alone stated (the rule goes by
/// the rows of a stated import's table, and these are rows). A filled module whose rows are all passed on can state syntax.
#[test]
fn a_name_is_passed_on_from_one_filled_module_to_the_next() {
    antt_terms::with_large_stack(|stack| {
        let files = [
            (
                "F",
                "from U.Again use x\nfrom U.Cites use c\n\na : Type 1\na = x\n",
            ),
            (
                "G",
                "from U.AsData use syntax ⟦◌⟧, x\n\na : Type 1\na = ⟦x⟧\n",
            ),
        ];
        let mut resolve = resolver(&Twins::of(good()), &files);
        let roots = ["F".to_string(), "G".to_string()];
        let c = check_modules(&roots, &mut resolve, CheckOptions::on(stack)).expect("it opens");
        for module in ["U.AsData", "U.Again", "U.Cites", "F", "G"] {
            assert_eq!((wrong(&c, module).as_str(), module), ("", module));
        }
    });
}

/// The checked file of the filled module is held to what the text's is: over one cache, each twin is taken from its file, or checked
/// again, or refused, in the same runs.
#[test]
fn the_checked_file_of_a_filled_module_is_held_to_what_a_texts_is() {
    let dir = std::env::temp_dir().join(format!("antt-plugin-uses-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let cache = dir.clone();
    // of each twin: whether something is wrong with it, and whether it came from the cache
    let run = move |twins: Twins| {
        let dir = cache.clone();
        antt_terms::with_large_stack(move |stack| {
            let mut resolve = resolver(&twins, &[]);
            let opts = CheckOptions {
                cache: Some(Cache { dir, threads: 0 }),
                ..CheckOptions::on(stack)
            };
            let roots = ["U.AsText".to_string(), "U.AsData".to_string()];
            let c = check_modules(&roots, &mut resolve, opts).expect("it opens");
            roots.map(|root| {
                let m = c.module(&root).expect("reported");
                let cached = matches!(m.origin, ModuleOrigin::Artifact { .. });
                (!wrong(&c, &root).is_empty(), cached)
            })
        })
    };
    let lines = || {
        let mut lines = good();
        lines.push(line("pub", "U.Priv", "", "P"));
        lines
    };
    let first = || Twins {
        priv_is_pub: true,
        ..Twins::of(lines())
    };
    let warm = || {
        run(first());
        assert_eq!(run(first()), [(false, true); 2]);
    };
    warm();
    // a row that no line names comes to the source: both files stand
    let more = format!("{M}\npub more : Type 1\nmore = Type 0\n");
    assert_eq!(run(Twins { m: more, ..first() }), [(false, true); 2]);
    warm();
    // a row that a line names goes
    let less = M.replace("pub x : Type 1", "x : Type 1");
    assert_eq!(run(Twins { m: less, ..first() }), [(true, false); 2]);
    warm();
    // a row that a line passes on with the right to unfold it loses that right
    let shut = M.replace("unfoldable pub wide", "pub wide");
    assert_eq!(run(Twins { m: shut, ..first() }), [(true, false); 2]);
    warm();
    // a module that a line passes on turns private, and no text has moved
    assert_eq!(run(Twins::of(lines())), [(true, false); 2]);
    warm();
    // a child comes that has the spelling of a row
    let kid = Twins {
        kid: Some("y"),
        ..first()
    };
    assert_eq!(run(kid), [(true, false); 2]);
    warm();
    // the same for a name that the module declares itself
    let declaring = |kid| Twins {
        declares: true,
        kid,
        ..Twins::of(Vec::new())
    };
    run(declaring(None));
    assert_eq!(run(declaring(None)), [(false, true); 2]);
    assert_eq!(run(declaring(Some("x"))), [(true, false); 2]);
    warm();
    // the lines themselves move
    let mut other = lines();
    other[1].rename = Some(nm("w"));
    let other = Twins {
        lines: other,
        ..first()
    };
    assert_eq!(run(other), [(false, false); 2]);
    let _ = std::fs::remove_dir_all(&dir);
}

/// A line whose module a limit stopped: nothing was found wrong with the line, and antt could not tell, as for a text.
#[test]
fn a_line_over_a_module_that_a_limit_stopped_is_not_at_fault() {
    let deep = format!(
        "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nabbrev pub x : ℕ\nx = {}zero{}\n",
        "suc (".repeat(3_000_000),
        ")".repeat(3_000_000)
    );
    for root in ["U.AsText", "U.AsData"] {
        let twins = Twins {
            m: deep.clone(),
            ..Twins::of(vec![line("pub", "U.M", "x", "")])
        };
        let verdict = antt_terms::with_large_stack(move |stack| {
            let mut resolve = resolver(&twins, &[]);
            let over = format!("from {root} use x\n");
            crate::session::check_with(&over, "Over", &mut resolve, CheckOptions::on(stack))
                .verdict()
        });
        assert_eq!(verdict, crate::session::Verdict::OutOfStack, "{root}");
    }
}

/// A module that is both stated and named by a line has the mark that the tree gives it: a private one is not passed on.
#[test]
fn a_stated_import_that_a_line_passes_on_is_held_to_its_mark() {
    for (priv_is_pub, holds) in [(true, ""), (false, "so `pub use` cannot pass it on")] {
        let twins = Twins {
            priv_is_pub,
            ..Twins::of(Vec::new())
        };
        let why = antt_terms::with_large_stack(move |stack| {
            let mut resolve = resolver(&twins, &[]);
            let roots = ["U.Both".to_string()];
            let c = check_modules(&roots, &mut resolve, CheckOptions::on(stack)).expect("it opens");
            wrong(&c, "U.Both")
        });
        assert!(
            why.contains(holds) && why.is_empty() == holds.is_empty(),
