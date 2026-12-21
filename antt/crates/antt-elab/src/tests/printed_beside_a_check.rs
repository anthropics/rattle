// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a run leaves in a cache directory that other processes check into at the same time: a print of built modules
//! ([`print_modules`]), and a check that can write no file for a module.

use crate::build::{Level, Lhs, Node};
use crate::fmt::FmtScope;
use crate::hash::Map;
use crate::plugin::{
    Bracket, BuiltImport, BuiltModule, Filling, Plugin, PluginModule, Plugins, Refusal, Scope,
    WithPlugins,
};
use crate::session::{
    Below, Cache, CheckOptions, CheckedFile, MemoryModules, ModuleOrigin, check_modules,
    print_modules,
};
use crate::span::Span;
use std::sync::Arc;

/// The text of `Gen.T`, which stands above the built module.
const ABOVE: &str = "from Gen.M use small\n\nabbrev pub t : Type 1\nt = small\n";

/// A plug-in with a module that it fills, `Gen.M`, which declares `small : Type 1`, `small = Type 0`, and a module of text, `Gen.T`.
#[derive(Default)]
struct Gen {
    /// run at the beginning of each fill: by then the session has read what lay in its cache directory
    meanwhile: Option<Box<dyn Fn() + Send + Sync>>,
    /// another state of the built module: `small : Type 2`, `small = Type 1`, under which `Gen.T` is ill-typed
    larger: bool,
    /// the identity leaves `larger` out, so a fill can differ from the module's file
    untold: bool,
    /// the built module imports the text `Low`, and may stand over a file below
    over_low: bool,
}

impl Plugin for Gen {
    fn root(&self) -> &str {
        "Gen"
    }
    fn describe(&self) -> String {
        "a plug-in with a built module under a text".into()
    }
    fn children(&self, name: &str) -> Option<Vec<crate::session::Child>> {
        Some(crate::session::Child::among(["Gen.M", "Gen.T"], name))
    }
    fn module(&self, name: &str) -> Result<PluginModule, String> {
        let built = match name {
            "Gen.M" => Some(BuiltModule {
                imports: (self
                    .over_low
                    .then(|| BuiltImport::new("Low", crate::span::Handle(0))))
                .into_iter()
                .collect(),
                ..Default::default()
            }),
            "Gen.T" => None,
            _ => return Err(format!("there is no module `{name}`")),
        };
        Ok(PluginModule {
            built,
            syntax: Vec::new(),
            // (what the built module is made of; the texts are the same under both states)
            identity: match name {
                "Gen.M" => (self.larger && !self.untold).to_string(),
                _ => String::new(),
            },
            keeps_its_imports: false,
        })
    }
    fn stands_below(&self) -> bool {
        self.over_low
    }
    fn build(&self, at: &Bracket<'_>, _: &mut Scope<'_, '_, '_>) -> Result<Node, Refusal> {
        Err(Refusal::new(at.whole, "it has no syntax"))
    }
    fn format(&self, at: &Bracket<'_>, _: &mut FmtScope<'_>) -> Result<String, Refusal> {
        Err(Refusal::new(at.whole, "it has no syntax"))
    }
    fn fill<'t>(
        &self,
        _: &str,
        mut m: Filling<'_, 't>,
        mut names: crate::names::NameTable<'_, 't>,
    ) -> Result<(), Refusal> {
        if let Some(meanwhile) = &self.meanwhile {
            meanwhile();
        }
        let at = Span::at(0);
        let mut g = m.builder().group(&[], &[]);
        let level = u32::from(self.larger);
        let (ty, body) = (
            g.universe(Level::num(level + 1), at),
            g.universe(Level::num(level), at),
        );
        g.clause(Lhs::Alias, body, Vec::new(), at);
        let name = names.given(&super::nm("small"), "this test", at)?;
        let out = m.submit(&names, &g.function(name, ty)?);
        assert!(out.refused.is_none(), "{:?}", out.refused);
        Ok(())
    }
}

/// A fresh directory under the system's temporary one, removed when it is dropped.
struct Dir(std::path::PathBuf);

impl Drop for Dir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

impl Dir {
    fn new(tag: &str) -> Dir {
        let dir = std::env::temp_dir().join(format!("antt-printed-{tag}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        Dir(dir)
    }
    fn cache(&self) -> Cache {
        Cache {
            dir: self.0.clone(),
            threads: 0,
        }
    }
    /// What lies at the module's place: nothing, a marker, a checked file in part, or a whole checked file.
    fn holds(&self, module: &str) -> &'static str {
        match std::fs::read(self.cache().path_of(module)) {
            Err(_) => "nothing",
            Ok(bytes) => match crate::artifact::Header::parse(&bytes) {
                Ok(header) if header.source_only => "a marker",
                Ok(header) if header.in_part() => "a file in part",
                Ok(_) => "a whole file",
                Err(_) => "what is no checked file",
            },
        }
    }
}

fn resolver(plugin: Gen) -> WithPlugins<'static> {
    let plugins = Plugins::new(vec![Arc::new(plugin) as Arc<dyn Plugin>]).expect("one");
    let low = ("Low", "pub data L : Type 0 where\n");
    let texts = [("Gen.T", ABOVE), low, ("Up", "from Gen.T use t\n")];
    let texts = Map::from_iter(texts.map(|(name, text)| (name.to_string(), text.to_string())));
    WithPlugins::new(Box::new(MemoryModules(texts)), plugins).expect("each root is a library")
}

fn both() -> [String; 2] {
    ["Gen.M".to_string(), "Gen.T".to_string()]
}

/// A print goes by the record of what was judged for what lies beneath the modules that it names. Those are filled, though they have lines. A check's record is left as it is.
#[test]
fn a_print_leaves_unread_what_stands_beneath() {
    antt_terms::with_large_stack(move |stack| {
        let (checked, prints) = (Dir::new("beneath-checked"), Dir::new("beneath-prints"));
        let over_low = || {
            resolver(Gen {
                over_low: true,
                ..Default::default()
            })
        };
        let options = |dir: &Dir, below: Option<&Dir>| CheckOptions {
            cache: Some(dir.cache()),
            cache_below: Vec::from_iter(below.map(|it| super::below::all_of(it.0.clone()))),
            session_wanted: false,
            ..CheckOptions::on(stack)
        };
        let check = || check_modules(&both(), &mut over_low(), options(&checked, None));
        assert!(check().expect("opens").accepted());
        std::fs::create_dir_all(&prints.0).expect("made");
        let print = |names: &[String], opts| {
            let made = print_modules(names, &mut over_low(), opts).expect("opens");
            assert!(made.checked.accepted() && made.checked.first_attempt.is_none());
            (made.checked.unread, made.prints.len())
        };
        let below = || options(&prints, Some(&checked));
        assert_eq!(print(&both()[1..], below()), (0, 0));
        assert_eq!(print(&both()[1..], below()), (2, 0));
        assert_eq!(print(&both(), below()), (1, 1));
        let mut more_steps = options(&checked, None);
        more_steps.limits.max_steps += 1;
        print(&both(), more_steps);
        assert_eq!(check().expect("opens").stood, both());
    });
}

/// A module that is printed is filled anew, so the lines above it are not believed. Here its file is gone, and the print does not start over for that.
#[test]
fn a_print_does_not_start_over_for_a_module_whose_file_is_gone() {
    antt_terms::with_large_stack(move |stack| {
        let (checked, prints) = (Dir::new("gone-checked"), Dir::new("gone-prints"));
        let over_low = || {
            resolver(Gen {
                over_low: true,
                ..Default::default()
            })
        };
        let options = |dir: &Dir, below: Option<&Dir>| CheckOptions {
            cache: Some(dir.cache()),
            cache_below: Vec::from_iter(below.map(|it| super::below::all_of(it.0.clone()))),
            session_wanted: false,
            ..CheckOptions::on(stack)
        };
        let up = ["Gen.M".to_string(), "Up".to_string()];
        let check = check_modules(&up, &mut over_low(), options(&checked, None));
        assert!(check.expect("opens").accepted());
        std::fs::create_dir_all(&prints.0).expect("made");
        let print = |names: &[String]| {
            let made = print_modules(names, &mut over_low(), options(&prints, Some(&checked)));
            let made = made.expect("opens").checked;
            made.accepted() && made.first_attempt.is_none()
        };
        assert!(print(&up[1..]));
        std::fs::remove_file(checked.cache().path_of("Gen.M")).expect("it goes");
        assert!(print(&up));
    });
}

/// A printed module has no checked file of this run's making, so no file can be written for the text above it. That says nothing
/// against the text, so no marker is left at its place: not in an empty directory, and not over the whole file that another
/// process's check has put there since this session read the directory.
#[test]
fn a_print_leaves_no_marker_above_what_it_prints() {
    antt_terms::with_large_stack(move |stack| {
        let options = |dir: &Dir| CheckOptions {
            cache: Some(dir.cache()),
            ..CheckOptions::on(stack)
        };
        // over an empty directory
