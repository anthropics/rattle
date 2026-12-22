
















                    .over_low
                    .then(|| BuiltImport::new("Low", crate::span::Handle(0))))
                "Gen.M" => (self.larger && !self.untold).to_string(),
                && !t.file_written,
                ..CheckOptions::on(stack)
                ..Default::default()
                ..Default::default()
                ..Default::default()
                ..Default::default()
                .collect(),
                .into_iter()
                _ => String::new(),
                archive: None,
                at: crate::session::FaultAt::Body,
                cache: Some(dir.cache()),
                declaration: "t".to_string(),
                dir: below.0.clone(),
                Err(_) => "what is no checked file",
                imports: (self
                larger,
                let (from, to) = (from.path_of(&module), to.path_of(&module));
                modules: Default::default(),
                Ok(_) => "a whole file",
                Ok(header) if header.in_part() => "a file in part",
                Ok(header) if header.source_only => "a marker",
                over_low: true,
                over_low: true,
                std::fs::copy(from, to).expect("copied");
                std::fs::create_dir_all(to.parent().expect("in the directory")).expect("made");
                under: vec![String::new()],
                untold: true,
            "Gen.M" => Some(BuiltModule {
            "Gen.T" => None,
            "{:?}",
            &shared,
            ("a whole file", "a file in part")
            ("a whole file", "a marker")
            ("nothing", "nothing")
            (alone.holds("Gen.M"), alone.holds("Gen.T")),
            (alone.holds("Gen.M"), alone.holds("Gen.T")),
            (alone.holds("Gen.M"), alone.holds("Gen.T")),
            (made.checked.unread, made.prints.len())
            ..CheckOptions::on(stack)
            ..CheckOptions::on(stack)
            ..CheckOptions::on(stack)
            ..CheckOptions::on(stack)
            ..CheckOptions::on(stack)
            ..CheckOptions::on(stack)
            ..CheckOptions::on(stack)
            ..CheckOptions::on(stack)
            ..Default::default()
            ..Default::default()
            ..Default::default()
            // (what the built module is made of; the texts are the same under both states)
            _ => return Err(format!("there is no module `{name}`")),
            assert!(!c.expect("opens").accepted());
            assert!(c.expect("opens").accepted());
            assert!(made.checked.accepted() && made.checked.first_attempt.is_none());
            assert_eq!((above.accepted(), from_its_file), (!larger, !larger));
            built,
            cache: Some(alone.cache()),
            cache: Some(dir.cache()),
            cache: Some(dir.cache()),
            cache: Some(dir.cache()),
            cache: Some(dir.cache()),
            cache: Some(dir.cache()),
            cache: Some(dir.cache()),
            cache: Some(own.cache()),
            cache_below: vec![Below {
            cache_below: Vec::from_iter(below.map(|it| super::below::all_of(it.0.clone()))),
            cache_below: Vec::from_iter(below.map(|it| super::below::all_of(it.0.clone()))),
            checked.cache().path_of("Gen.T"),
            checked.cache().path_of("Gen.T"),
            dir
            dir: self.0.clone(),
            Err(_) => "nothing",
            for module in both() {
            g.universe(Level::num(level + 1), at),
            g.universe(Level::num(level), at),
            identity: match name {
            keeps_its_imports: false,
            keeps_records: |_, _| false,
            larger(Some(Box::new(meanwhile) as Box<dyn Fn() + Send + Sync>)),
            larger: true,
            larger: true,
            let above = made.checked.module("Gen.T").expect("reported");
            let c = check_modules(&both(), &mut resolver(Gen::default()), options);
            let c = crate::session::with_planted_fault(fault, check);
            let carried = dir.0.join("carried");
            let check = || check_modules(&both(), &mut resolver(plugin), options(dir));
            let dir = Dir::new(tag);
            let fault = crate::session::Fault {
            let from_its_file = above.origin.taken_from_its_file().is_some();
            let made = made.expect("opens").checked;
            let made = print_modules(&both(), &mut resolver(plugin), options()).expect("opens");
            let made = print_modules(names, &mut over_low(), options(&prints, Some(&checked)));
            let made = print_modules(names, &mut over_low(), opts).expect("opens");
            let options = CheckOptions {
            let plugin = Gen {
            made.accepted() && made.first_attempt.is_none()
            matches!(&t.origin, ModuleOrigin::SourceOnly(why) if why.starts_with("Unadmitted"))
            meanwhile();
            meanwhile,
            meanwhile,
            meanwhile: Some(Box::new(meanwhile)),
            Ok(bytes) => match crate::artifact::Header::parse(&bytes) {
            resolver(Gen {
            resolver(Gen {
            session_wanted: false,
            session_wanted: false,
            session_wanted: false,
            shared.cache().path_of("Gen.T"),
            shared.cache().path_of("Gen.T"),
            std::fs::copy(&from, &to).expect("copied");
            std::fs::copy(&from, &to).expect("copied");
            std::fs::create_dir_all(&carried).expect("made");
            std::fs::create_dir_all(to.parent().expect("in the directory")).expect("made");
            std::fs::create_dir_all(to.parent().expect("in the directory")).expect("made");
            std::fs::write(carried.join("Gen.M.oantt"), "a stand-in").expect("written");
            syntax: Vec::new(),
            t.origin
            threads: 0,
            }
            })
            })
            }),
            },
            },
            };
            };
            };
            }],
        "a plug-in with a built module under a text".into()
        "Gen"
        &self,
        );
        );
        );
        );
        );
        );
        );
        );
        // (the built module was filled and printed, with its file below in sight)
        // a check fills a directory
        // alone, the check that refuses the text leaves a marker
        // another process's check ends while this one prints: its files come into the directory after this session has read it
        // its file for the text comes into the directory after the refusing check has read it
        // over an empty directory
        // the control
        // the next check over that state reads the file, finds it unusable, and refuses the text as before
        // the next check over that state reads the file, finds it unusable, and refuses the text as before
        // the other process's check, over the state under which the text is well typed
        _: &str,
        assert!(
        assert!(!alone.0.join("carried").exists());
        assert!(!c.accepted());
        assert!(!c.expect("opens").accepted());
        assert!(!c.expect("opens").accepted());
        assert!(c.expect("opens").accepted());
        assert!(c.expect("opens").accepted());
        assert!(c.expect("opens").accepted());
        assert!(c.expect("opens").accepted());
        assert!(check().expect("opens").accepted());
        assert!(check.expect("opens").accepted());
        assert!(made.checked.accepted());
        assert!(made.checked.accepted());
        assert!(made.expect("opens").checked.accepted());
        assert!(made.expect("opens").checked.accepted());
        assert!(out.refused.is_none(), "{:?}", out.refused);
        assert!(print(&up));
        assert!(print(&up[1..]));
        assert!(read_at.is_some_and(|at| at.starts_with(&below.0)));
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!((checked.holds("Gen.M"), checked.holds("Gen.T")), whole);
        assert_eq!((shared.holds("Gen.M"), shared.holds("Gen.T")), whole);
        assert_eq!(built.checked_file, judged);
        assert_eq!(check().expect("opens").stood, both());
        assert_eq!(holds(&below.0), before);
        assert_eq!(print(&both(), below()), (1, 1));
        assert_eq!(print(&both()[1..], below()), (0, 0));
        assert_eq!(print(&both()[1..], below()), (2, 0));
        assert_eq!(printed, ["Gen.M"]);
        assert_eq!(shared.holds("Gen.T"), "a file in part");
        assert_eq!(shared.holds("Gen.T"), "a marker");
        assert_eq!(shared.holds("Gen.T"), "a whole file");
        assert_eq!(shared.holds("Gen.T"), "a whole file");
        assert_ne!(holds(&alone.0), before);
        Cache {
        Dir(dir)
        Err(Refusal::new(at.whole, "it has no syntax"))
        Err(Refusal::new(at.whole, "it has no syntax"))
        for larger in [false, true] {
        g.clause(Lhs::Alias, body, Vec::new(), at);
        if let Some(meanwhile) = &self.meanwhile {
        let (below, own) = (filled("print-below"), Dir::new("print-over"));
        let (checked, prints) = (Dir::new("beneath-checked"), Dir::new("beneath-prints"));
        let (checked, prints) = (Dir::new("gone-checked"), Dir::new("gone-prints"));
        let (from, to) = (
        let (from, to) = (
        let (from, to) = (checked.cache(), shared.cache());
        let (ty, body) = (
        let _ = std::fs::remove_dir_all(&dir);
        let _ = std::fs::remove_dir_all(&self.0);
        let alone = Dir::new("alone");
        let alone = Dir::new("in-part-alone");
        let alone = Dir::new("refused-alone");
        let alone = filled("print-alone");
        let at = Span::at(0);
        let before = holds(&alone.0);
        let before = holds(&below.0);
        let below = || options(&prints, Some(&checked));
        let built = made.checked.module("Gen.M").expect("reported");
        let built = match name {
        let c = check_modules(&both(), &mut resolver(Gen::default()), options(&checked));
        let c = check_modules(&both(), &mut resolver(Gen::default()), options(&checked));
        let c = check_modules(&both(), &mut resolver(Gen::default()), options(&checked));
        let c = check_modules(&both(), &mut resolver(Gen::default()), options());
        let c = check_modules(&both(), &mut resolver(larger(None)), options(&alone));
        let c = check_modules(&both(), &mut resolver(larger(None)), options(&shared));
        let c = check_modules(&both(), &mut resolver(plugin), options(&shared)).expect("opens");
        let check = check_modules(&up, &mut over_low(), options(&checked, None));
        let check = || check_modules(&both(), &mut over_low(), options(&checked, None));
        let checked = Dir::new("accepted");
        let checked = Dir::new("checked");
        let checked = Dir::new("in-part-accepted");
        let dir = Dir::new("otherwise");
        let dir = std::env::temp_dir().join(format!("antt-printed-{tag}-{}", std::process::id()));
        let filled = |tag: &str| {
        let judged = CheckedFile::PassedOver("it holds; the module is filled to be printed".into());
        let larger = |meanwhile| Gen {
        let larger = |meanwhile| Gen {
        let level = u32::from(self.larger);
        let made = print_modules(&both(), &mut resolver(Gen::default()), options(&alone));
        let made = print_modules(&both(), &mut resolver(Gen::default()), options).expect("opens");
        let made = print_modules(&both(), &mut resolver(Gen::default()), options).expect("opens");
        let made = print_modules(&both(), &mut resolver(plugin), options(&shared));
        let meanwhile = move || {
        let meanwhile = move || {
        let meanwhile = move || {
        let mut g = m.builder().group(&[], &[]);
        let mut more_steps = options(&checked, None);
        let name = names.given(&super::nm("small"), "this test", at)?;
        let options = CheckOptions {
        let options = CheckOptions {
        let options = |dir: &Dir, below: Option<&Dir>| CheckOptions {
        let options = |dir: &Dir, below: Option<&Dir>| CheckOptions {
        let options = |dir: &Dir| CheckOptions {
        let options = |dir: &Dir| CheckOptions {
        let options = |dir: &Dir| CheckOptions {
        let options = || CheckOptions {
        let out = m.submit(&names, &g.function(name, ty)?);
        let over_low = || {
        let over_low = || {
        let plugin = Gen {
        let plugin = larger(Some(Box::new(meanwhile) as Box<dyn Fn() + Send + Sync>));
        let print = |names: &[String], opts| {
        let print = |names: &[String]| {
        let printed: Vec<&str> = made.prints.iter().map(|(name, _)| &**name).collect();
        let read_at = built.checked_file_at.as_ref();
        let refuses = |plugin: Gen, dir: &Dir| {
        let shared = Dir::new("in-part-beside");
        let shared = Dir::new("refused-beside");
        let shared = Dir::new("shared");
        let t = c.module("Gen.T").expect("reported");
        let up = ["Gen.M".to_string(), "Up".to_string()];
        let whole = ("a whole file", "a whole file");
        match std::fs::read(self.cache().path_of(module)) {
        more_steps.limits.max_steps += 1;
        mut m: Filling<'_, 't>,
        mut names: crate::names::NameTable<'_, 't>,
        Ok(())
        Ok(PluginModule {
        print(&both(), more_steps);
        refuses(
        refuses(larger(None), &alone);
        refuses(larger(None), &shared);
        self.over_low
        Some(crate::session::Child::among(["Gen.M", "Gen.T"], name))
        std::fs::create_dir_all(&prints.0).expect("made");
        std::fs::create_dir_all(&prints.0).expect("made");
        std::fs::remove_file(checked.cache().path_of("Gen.M")).expect("it goes");
        }
        }
        }
        }
        })
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
    ) -> Result<(), Refusal> {
    /// another state of the built module: `small : Type 2`, `small = Type 1`, under which `Gen.T` is ill-typed
    /// run at the beginning of each fill: by then the session has read what lay in its cache directory
    /// the built module imports the text `Low`, and may stand over a file below
    /// the identity leaves `larger` out, so a fill can differ from the module's file
    /// What lies at the module's place: nothing, a marker, a checked file in part, or a whole checked file.
    ["Gen.M".to_string(), "Gen.T".to_string()]
    antt_terms::with_large_stack(move |stack| {
    antt_terms::with_large_stack(move |stack| {
    antt_terms::with_large_stack(move |stack| {
    antt_terms::with_large_stack(move |stack| {
    antt_terms::with_large_stack(move |stack| {
    antt_terms::with_large_stack(move |stack| {
    antt_terms::with_large_stack(move |stack| {
    Below, Cache, CheckOptions, CheckedFile, MemoryModules, ModuleOrigin, check_modules,
    Bracket, BuiltImport, BuiltModule, Filling, Plugin, PluginModule, Plugins, Refusal, Scope,
    fn build(&self, at: &Bracket<'_>, _: &mut Scope<'_, '_, '_>) -> Result<Node, Refusal> {
    fn cache(&self) -> Cache {
    fn children(&self, name: &str) -> Option<Vec<crate::session::Child>> {
    fn describe(&self) -> String {
    fn drop(&mut self) {
    fn fill<'t>(
    fn format(&self, at: &Bracket<'_>, _: &mut FmtScope<'_>) -> Result<String, Refusal> {
    fn holds(&self, module: &str) -> &'static str {
    fn module(&self, name: &str) -> Result<PluginModule, String> {
    fn new(tag: &str) -> Dir {
    fn root(&self) -> &str {
    fn stands_below(&self) -> bool {
    larger: bool,
    let low = ("Low", "pub data L : Type 0 where\n");
    let plugins = Plugins::new(vec![Arc::new(plugin) as Arc<dyn Plugin>]).expect("one");
    let texts = [("Gen.T", ABOVE), low, ("Up", "from Gen.T use t\n")];
    let texts = Map::from_iter(texts.map(|(name, text)| (name.to_string(), text.to_string())));
    meanwhile: Option<Box<dyn Fn() + Send + Sync>>,
    over_low: bool,
    print_modules,
    untold: bool,
    use super::below::holds;
    WithPlugins,
    WithPlugins::new(Box::new(MemoryModules(texts)), plugins).expect("each root is a library")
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
    });
    });
    });
    });
    });
    });
    });
#[derive(Default)]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! ([`print_modules`]), and a check that can write no file for a module.
//! What a run leaves in a cache directory that other processes check into at the same time: a print of built modules
/// A check leaves a CHECKED FILE IN PART for a text which it refuses. That file gives way like the marker: to a whole file of the same text that
/// A check that can write no checked file for a text which it refuses records that by a marker. The marker gives way to a whole file of
/// A fresh directory under the system's temporary one, removed when it is dropped.
/// A module that is printed is filled anew, so the lines above it are not believed. Here its file is gone, and the print does not start over for that.
/// A plug-in with a module that it fills, `Gen.M`, which declares `small : Type 1`, `small = Type 0`, and a module of text, `Gen.T`.
/// A print goes by the record of what was judged for what lies beneath the modules that it names. Those are filled, though they have lines. A check's record is left as it is.
/// A print writes nothing into a directory that it is given to read only ([`CheckOptions::cache_below`]).
/// A printed module has no checked file of this run's making, so no file can be written for the text above it. That says nothing
/// again, and then puts its marker over the file, which it has judged. (A fault is planted in the refusing checks. Without it a refused declaration leaves a checked file in part and no marker,
/// against the text, so no marker is left at its place: not in an empty directory, and not over the whole file that another
/// another process has written since the check read the directory. The check then writes nothing at the place, and says so: in that run the module has no file. A later check over the first
/// as the next test shows.)
/// process's check has put there since this session read the directory.
/// same), the checked file of the text above it, which is loaded, and a folder named as the folder of carried parts is, with a
/// session does.
/// stand-in file in it. The control: given the same directory as its cache's own, the same print removes that folder, as every
/// state finds the whole file unusable, refuses the text again, and then puts its file in part over the file, which it has judged.
/// state of what it imports. The file misleads nobody: a later check over the first state finds it unusable, refuses the text
/// The directory holds the checked file of the module that is printed (the print finds that it holds, and fills the module all the
/// the same text that another process has written since the check read the directory: that process checked the text over another
/// The text above a printed module is taken from its file only if the fill came to what the module's file shows.
/// The text of `Gen.T`, which stands above the built module.
const ABOVE: &str = "from Gen.M use small\n\nabbrev pub t : Type 1\nt = small\n";
fn a_file_in_part_gives_way_to_a_whole_file_that_was_written_since() {
fn a_marker_gives_way_to_a_whole_file_that_was_written_since() {
fn a_print_does_not_start_over_for_a_module_whose_file_is_gone() {
fn a_print_leaves_no_marker_above_what_it_prints() {
fn a_print_leaves_unread_what_stands_beneath() {
fn a_print_takes_nothing_on_trust_over_a_fill_that_came_out_otherwise() {
fn a_print_writes_nothing_below() {
fn both() -> [String; 2] {
fn resolver(plugin: Gen) -> WithPlugins<'static> {
impl Dir {
impl Drop for Dir {
impl Plugin for Gen {
struct Dir(std::path::PathBuf);
struct Gen {
use crate::build::{Level, Lhs, Node};
use crate::fmt::FmtScope;
use crate::hash::Map;
use crate::plugin::{
use crate::session::{
use crate::span::Span;
use std::sync::Arc;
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
