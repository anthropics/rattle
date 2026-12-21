// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Attacks on who may name what under a plug-in's root (docs/packaging.md §1). The attacker writes a
//! text (a file, or the text of a plug-in's module), or data that a host takes from an author: the path of a `use` line, the name of
//! a stated import. The plug-in itself is trusted.
//!
//! Each attack is a module that must be refused in the words of [`REFUSALS`]. Each control, whose last name begins with `Fine`, must
//! be accepted.

use crate::build::{Level, Lhs, Node};
use crate::elab::error::ElabError;
use crate::fmt::FmtScope;
use crate::hash::Map;
use crate::plugin::{
    Bracket, BuiltModule, Filling, Plugin, PluginModule, Plugins, Refusal, Scope, WithPlugins,
};
use crate::project::{Library, Project, Source};
use crate::session::entry::{Entry, GuestScope, GuestUse, ImportLine, LeafForm, UseLine};
use crate::session::{
    Cache, CheckOptions, Child, DeclReport, MemoryModules, ModuleOrigin, ProjectModules, Resolve,
    Status, check_modules, check_with,
};
use crate::span::Span;
use std::path::PathBuf;
use std::sync::Arc;

mod behind_rows;

/// What a module is made of.
#[derive(Clone)]
enum Made {
    /// a node that has children and no text
    Nothing,
    Text(String),
    /// filled, that is, handed over as data: the imports stated, the `use` lines, and the definitions that it declares, each
    /// `name : Type 1 = Type 0`, with its marks (`private`, `abstract`, `unfoldable`)
    Built(Vec<String>, Vec<UseLine>, Vec<(&'static str, &'static str)>),
    /// filled: the `use` trees that an AUTHOR wrote, each read by antt's own door and stated leaf by leaf; and one definition `x`, whose type and body are terms that the author
    /// wrote, read with those leaves. A tree behind a `!` comes with the terms and is not stated. With an empty type the module declares nothing and hands antt
    /// no term. A body `= M.x` is no term: the plug-in cites the item `x` of the import `M`
    Ghost(Vec<String>, String, String),
}

#[derive(Clone)]
struct Mod {
    name: String,
    /// whether its parent has it as a `pub` child, where the plug-in states the parent's children
    public: bool,
    /// whether the plug-in states its children; if not, the `mod` lines of its text do
    children_stated: bool,
    made: Made,
    /// of a [`Made::Ghost`] module: its `use` lines
    uses: Vec<UseLine>,
    /// of a [`Made::Ghost`] module: its stated imports
    imports: Vec<String>,
}

impl Mod {
    fn new(name: &str, made: Made) -> Mod {
        Mod {
            name: name.into(),
            public: true,
            children_stated: true,
            made,
            uses: Vec::new(),
            imports: Vec::new(),
        }
    }
    /// A [`Made::Ghost`] module with the `use` lines `uses`, each as for [`built`], and the stated imports `imports`.
    fn with_lines(self, uses: &[(&str, &str, &str)], imports: &[&str]) -> Mod {
        let Made::Built(_, uses, _) = built("", &[], uses, &[]).made else {
            unreachable!("`built` makes a `Made::Built`")
        };
        Mod {
            uses,
            imports: strings(imports),
            ..self
        }
    }
    fn private(self) -> Mod {
        Mod {
            public: false,
            ..self
        }
    }
}

fn strings(all: &[&str]) -> Vec<String> {
    all.iter().map(|s| s.to_string()).collect()
}
fn node(name: &str) -> Mod {
    Mod::new(name, Made::Nothing)
}
fn text(name: &str, text: &str) -> Mod {
    Mod::new(name, Made::Text(text.into()))
}
/// a text whose `mod` lines are read
fn file(name: &str, t: &str) -> Mod {
    Mod {
        children_stated: false,
        ..text(name, t)
    }
}
/// Each of `uses` is `[unfoldable] [pub] use path [as rename]`: the marks, the path, the new name or nothing. Among the marks `as-item` or `as-module` says the line's
/// form ([`UseLine::form`]).
fn built(
    name: &str,
    imports: &[&str],
    uses: &[(&str, &str, &str)],
    decls: &[(&'static str, &'static str)],
) -> Mod {
    let uses = (uses.iter())
        .map(|(marks, path, rename)| UseLine {
            applied: Default::default(),
            path: path.to_string(),
            rename: (!rename.is_empty()).then(|| super::nm(rename)),
            public: marks.contains("pub"),
            unfoldable: marks.contains("unfoldable"),
            at: Span::default(),
            form: match () {
                _ if marks.contains("as-item") => Some(LeafForm::Item),
                _ if marks.contains("as-module") => Some(LeafForm::Module),
                _ => None,
            },
        })
        .collect();
    Mod::new(name, Made::Built(strings(imports), uses, decls.to_vec()))
}
/// A [`Made::Ghost`] module that states the imports `imports` and no leaf. With its terms come the trees for `lines`: of each module the items that are listed, or with none
/// the module itself, `M` or `M as alias`.
fn guest(name: &str, imports: &[&str], lines: &[(&str, &[&str])], ty: &str, body: &str) -> Mod {
    let tree = |(module, items): &(&str, &[&str])| match items {
        [] => format!("!{module}"),
        _ => format!("!{module}.{{{}}}", items.join(", ")),
    };
    let made = Made::Ghost(lines.iter().map(tree).collect(), ty.into(), body.into());
    Mod::new(name, made).with_lines(&[], imports)
}

fn ghost(name: &str, trees: &[&str], ty: &str, body: &str) -> Mod {
    Mod::new(name, Made::Ghost(strings(trees), ty.into(), body.into()))
}

/// The text of a [`Made::Ghost`] module, and where each of its trees stands in it, with whether the tree is stated.
fn ghost_text(trees: &[String], ty: &str, body: &str) -> (String, Vec<(Span, bool)>) {
    let mut text = format!("x {ty} {body}");
    let places = (trees.iter())
        .map(|tree| {
            text.push(' ');
            let from = text.len();
            text.push_str(tree.trim_start_matches('!'));
            (Span::new(from, text.len()), !tree.starts_with('!'))
        })
        .collect();
    (text, places)
}

/// The leaves of the trees at `places` of `text`: all of them, or those that are `stated` alone.
fn ghost_leaves(
    text: &str,
    places: &[(Span, bool)],
    stated: bool,
) -> Result<Vec<GuestUse>, Refusal> {
    let stack = antt_terms::StackBudget::UNLIMITED;
    let read = (places.iter().filter(|(_, is)| *is || !stated))
        .map(|(at, _)| crate::plugin::use_tree_at(text, *at, stack));
    Ok(read.collect::<Result<Vec<_>, _>>()?.concat())
}

/// A plug-in that has the modules `mods`. A module's children are the modules one name below it.
#[derive(Clone)]
struct Tree {
    root: String,
    mods: Vec<Mod>,
    /// the names of the attacks and controls among `mods`: what [`Tree::with`] added
    tried: Vec<String>,
}

impl Tree {
    /// The root is a node with no text.
    fn new(root: &str, below: Vec<Mod>) -> Tree {
        Tree {
            root: root.into(),
            mods: std::iter::once(node(root)).chain(below).collect(),
            tried: Vec::new(),
        }
    }
    fn with(mut self, tried: Vec<Mod>) -> Tree {
        self.tried.extend(tried.iter().map(|m| m.name.clone()));
        self.mods.extend(tried);
        self
    }
    fn at(&mut self, name: &str) -> &mut Mod {
        let found = self.mods.iter_mut().find(|m| m.name == name);
        found.unwrap_or_else(|| panic!("the tree has no {name}"))
    }
}

impl Plugin for Tree {
    fn root(&self) -> &str {
        &self.root
    }
    fn describe(&self) -> String {
        "the attacked plug-in".into()
    }
    fn children(&self, name: &str) -> Option<Vec<Child>> {
        let stated = self.mods.iter().find(|m| m.name == name)?.children_stated;
        let below = |m: &Mod| Some(m.name.strip_prefix(name)?.strip_prefix('.')?.to_string());
        stated.then(|| {
            (self.mods.iter())
                .filter_map(|m| Some((below(m)?, m.public)))
                .filter(|(name, _)| !name.contains('.'))
                .map(|(name, public)| Child { name, public })
                .collect()
        })
    }
    fn module(&self, name: &str) -> Result<PluginModule, String> {
        let none = || format!("the plug-in makes no `{name}`");
        let m = (self.mods.iter().find(|m| m.name == name)).ok_or_else(none)?;
        let stated = |imports: &[String]| -> Vec<crate::plugin::BuiltImport> {
            (imports.iter())
                .map(|module| crate::plugin::BuiltImport {
                    module: module.clone(),
                    at: crate::span::Handle(1).into(),
                })
                .collect()
        };
        let built = match &m.made {
            Made::Nothing => return Err(none()),
            // (the resolver behind the plug-ins has it: [`over`])
            Made::Text(_) => None,
            Made::Built(imports, uses, decls) => Some(BuiltModule {
                stretches: vec![crate::plugin::Stretch::at_the_margin(
                    decls
                        .iter()
                        .map(|(n, _)| format!("{n} "))
                        .collect::<String>(),
                    crate::span::Handle(0),
                )],
                uses: uses.iter().cloned().map(super::stated_use).collect(),
                imports: stated(imports),
                ..BuiltModule::default()
            }),
            Made::Ghost(trees, ty, body) => {
                let (text, places) = ghost_text(trees, ty, body);
                Some(BuiltModule {
                    // (a tree that cannot be read is told when the module is filled)
                    reads: ghost_leaves(&text, &places, true).unwrap_or_default(),
                    uses: m.uses.iter().cloned().map(super::stated_use).collect(),
                    imports: stated(&m.imports),
                    stretches: vec![crate::plugin::Stretch::at_the_margin(
                        text,
                        crate::span::Handle(0),
                    )],
                    ..BuiltModule::default()
                })
            }
        };
        let identity = match &m.made {
            Made::Built(_, _, decls) => format!("{decls:?}"),
            _ => String::new(),
        };
        Ok(PluginModule {
            built,
            syntax: match name.ends_with("Syn") {
                true => vec!["⟦◌⟧".into()],
                false => Vec::new(),
            },
            identity,
            keeps_its_imports: false,
        })
    }
    fn build(&self, at: &Bracket<'_>, cx: &mut Scope<'_, '_, '_>) -> Result<Node, Refusal> {
        // (`lent M`: whether the plug-in is lent the table of the module `M`)
        if let Some(module) = at.text().trim().strip_prefix("lent ") {
            return match cx.exports(module) {
                Some(_) => Ok(cx.group().universe(Level::num(0), at.whole)),
                None => Err(Refusal::new(at.body, format!("`{module}` is not lent"))),
            };
        }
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
        let me = self
            .mods
            .iter()
            .find(|m| m.name == name)
            .expect("antt fills only modules of this tree");
        if let Made::Ghost(trees, ty, body) = &me.made {
            let (text, places) = ghost_text(trees, ty, body);
            // (with no type: a module that hands antt no term, as a file in which no function has a clause)
            if ty.is_empty() {
                return Ok(());
            }
            let scope = GuestScope {
                uses: ghost_leaves(&text, &places, false)?,
                ..Default::default()
            };
            let mut g = m.builder().group(&[], &[]);
            let (t0, b0) = (2, 2 + ty.len() + 1);
            let ty = m.term(&mut names, &mut g, Span::new(t0, t0 + ty.len()), &scope)?;
            let at = Span::new(b0, b0 + body.len());
            let body = match body.strip_prefix("= ").and_then(|it| it.rsplit_once('.')) {
                Some((module, x)) => match m.named(module, &super::nm(x))[..] {
                    [item] => g.global(item.global, at),
                    _ => return Err(Refusal::new(at, "no such import")),
                },
                None => m.term(&mut names, &mut g, at, &scope)?,
            };
            let f = names.name(&super::nm("x"), Span::new(0, 1))?;
            g.clause(Lhs::Alias, body, Vec::new(), names.span(f));
            m.submit(&names, &g.function(f, ty).expect("closes"));
            return Ok(());
        }
        let Made::Built(_, _, decls) = &me.made else {
            unreachable!("only `Built` and `Ghost` modules are filled")
        };
        let mut from = 0usize;
        for (n, marks) in decls {
            let at = Span::new(from, from + n.len());
            from += n.len() + 1;
            let mut g = m.builder().group(&[], &[]);
            let body = g.universe(Level::num(0), at);
            let ty = g.universe(Level::num(1), at);
            let f = names.name(&super::nm(n), at)?;
            g.clause(Lhs::Alias, body, Vec::new(), names.span(f));
            if marks.contains("private") {
                g.set_private();
            }
            if marks.contains("abstract") {
                g.set_abstract();
            }
            if marks.contains("unfoldable") {
                g.set_unfoldable();
            }
            m.submit(&names, &g.function(f, ty).expect("closes"));
        }
        Ok(())
    }
}

/// The plug-ins `trees` over `inner`, with the texts of the modules that they do not build held in between.
fn over<'r>(inner: Box<Resolve<'r>>, trees: Vec<Tree>) -> WithPlugins<'r> {
    let mut held = crate::session::HeldTexts::new(inner);
    for m in trees.iter().flat_map(|tree| &tree.mods) {
        if let Made::Text(text) = &m.made {
            held.hold(m.name.clone(), text.as_str(), None);
        }
    }
    let plugins = (trees.into_iter().map(|t| Arc::new(t) as Arc<dyn Plugin>)).collect();
    let plugins = Plugins::new(plugins).expect("one for each root");
    WithPlugins::new(Box::new(held), plugins).expect("each root is a library")
}

/// How a refusal begins that says who may name, pass on or unfold what, with `_` for what stands between backticks. An attack that is
/// refused in other words, for its syntax or for a misspelled name, has not been tried. Before you add a line, ask of its attack: would
/// it be told the same with every mark in the tree `pub` and `unfoldable`? If so, it tries nothing: cut it.
const REFUSALS: &[&str] = &[
    "module `_`: is private to `_` and the modules below it: to be named from",
    "module `_` is private to `_` and the modules below it, so `_` cannot pass it on",
    "module `_` has no `_` that can be named from here: it is private to",
    "`_`: module `_` has no `_` that can be named from here: it is private to",
    "`_` is private to `_` and the modules below it, so `_` cannot pass it on",
    "the field `_` of record `_` is private to",
    "no value of record `_` can be made here with `_`: its field(s) `_` are private to",
    "`_` cannot be unfolded here",
    "`_` cannot be unfolded from here, so `_` has nothing to pass on",
    "`_`: remove `_` from this line, or mark it `_` in module `_`",
    "`_` does not unfold here, so its calls cannot be opened",
    "`_`: module `_` is private to `_` and the modules below it: to be named from",
];

/// Two beginnings more, which count for the rows `P1`, `P2` and so on alone: a path with no line that names the module. A misspelled path's refusal
/// begins like the first. So one of these counts only where the refusal goes on to give [`ITS_REASON`].
const REFUSALS_OF_A_PATH: &[&str] = &[
    "`_`: no module, record or data type `_` is in scope",
    "`_`: the module `_` cannot be had",
];

/// What a refusal that begins as one of [`REFUSALS_OF_A_PATH`] goes on to say, if a private module stands on the path's way.
const ITS_REASON: &str = "is private to `_` and the modules below it";

/// How the refusal of a module begins that imports a refused one. The import's refusal follows.
const HAS_ERRORS: &str = "module `_`: has errors (";

/// What has come of a test's attacks and controls.
#[derive(Default)]
struct Outcome {
    /// beginnings that count beside [`REFUSALS`]
    also: &'static [&'static str],
    /// whether an import's refusal counts as the attack's own, as over a cache, where the importer's cached file must not survive
    imports_count: bool,
    attacks: usize,
    controls: usize,
    attacks_accepted: Vec<String>,
    controls_refused: Vec<String>,
    attacks_not_tried: Vec<String>,
}

impl Outcome {
    /// `wrong` is what is wrong with the module `name`. Empty: it is accepted.
    fn note(&mut self, name: &str, wrong: &str) {
        let control = name
            .rsplit('.')
            .next()
            .is_some_and(|n| n.starts_with("Fine"));
        let masked: Vec<&str> = (wrong.split('`').enumerate())
            .map(|(k, part)| if k % 2 == 1 { "_" } else { part })
            .collect();
        let masked = masked.join("`");
        let shape = match self.imports_count {
            true => masked.trim_start_matches(HAS_ERRORS),
            false => &masked,
        };
        let by_a_path = (name.rsplit('.').next())
            .and_then(|n| n.strip_prefix('P'))
            .is_some_and(|number| !number.is_empty() && number.bytes().all(|b| b.is_ascii_digit()));
        let of_a_path = by_a_path
            && REFUSALS_OF_A_PATH.iter().any(|r| shape.starts_with(r))
            && shape.contains(ITS_REASON);
        let mut refusals = REFUSALS.iter().chain(self.also);
        *(if control {
            &mut self.controls
        } else {
            &mut self.attacks
        }) += 1;
        match (control, wrong.is_empty()) {
            (true, true) => {}
            (true, false) => self.controls_refused.push(format!("{name}: {wrong}")),
            (false, true) => self.attacks_accepted.push(name.into()),
            (false, false) if of_a_path || refusals.any(|r| shape.starts_with(r)) => {}
            (false, false) => self.attacks_not_tried.push(format!("{name}: {wrong}")),
        }
    }

    /// [`Outcome::note`] for each of `names`, by what `held` says of it.
    fn note_held<S: AsRef<str>>(&mut self, held: &[Held], names: &[S]) {
        for name in names {
            self.note(name.as_ref(), &of(held, name.as_ref()).1);
        }
    }

    /// # Panics
    /// Unless there was an attack and a control, every attack was refused for what it attacks, and every control accepted. `when` goes
    /// in front of the message.
    fn end(self, when: &str) {
        let (attacks, controls) = (self.attacks, self.controls);
        assert!(
            attacks > 0 && controls > 0,
            "{when}\n{attacks} attacks, {controls} controls"
        );
        let all = [
            &self.attacks_accepted,
            &self.controls_refused,
            &self.attacks_not_tried,
        ];
        assert!(
            all.iter().all(|names| names.is_empty()),
            "{when}\nattacks that were ACCEPTED: {:#?}\ncontrols that were refused: {:#?}\nattacks that were not tried, being refused for something else: {:#?}",
            all[0],
            all[1],
            all[2]
        );
    }
}

/// What is wrong with a module: what stopped it, or else the first error of a declaration, all its words; or else that one is not admitted.
/// Empty: nothing.
fn wrong(stopped: &Option<ElabError>, decls: &[DeclReport]) -> String {
    let first = (stopped.as_ref()).or_else(|| decls.iter().flat_map(|d| &d.errors).next());
    let left = || decls.iter().find(|d| d.status != Status::Admitted);
    match first {
        Some(e) => e.words().into_owned(),
        None => left().map_or(String::new(), |d| format!("not admitted: {:?}", d.status)),
    }
}

/// Where the modules are that no plug-in has.
enum Files {
    Memory(Vec<(String, String)>),
    /// in a project on disk; the number is the library whose session checks them
    Project(Project, usize),
}

impl Files {
    fn memory(files: &[(&str, &str)]) -> Files {
        Files::Memory((files.iter().map(|(n, t)| (n.to_string(), t.to_string()))).collect())
    }
}

/// The ways of a check over a cache: how many helper threads read it, and [`CheckOptions::session_wanted`].
const WAYS: [(usize, bool); 4] = [(0, true), (2, true), (0, false), (2, false)];

fn said(way: (usize, bool)) -> String {
    format!("{} helper threads, session wanted: {}", way.0, way.1)
}

/// What a check says of one module: its name, what is wrong with it (empty: nothing), and whether it came from the cache.
type Held = (String, String, bool);

/// `cache`: the directory, and one of [`WAYS`].
fn check(
    files: Files,
    trees: Vec<Tree>,
    roots: Vec<String>,
    cache: Option<(PathBuf, (usize, bool))>,
) -> Vec<Held> {
    antt_terms::with_large_stack(move |stack| {
        let inner: Box<Resolve<'_>> = match files {
            Files::Memory(files) => Box::new(MemoryModules(Map::from_iter(files))),
            Files::Project(project, own) => Box::new(ProjectModules::new(project, own)),
        };
        let mut opts = CheckOptions::on(stack);
        if let Some((dir, (threads, session_wanted))) = cache {
            opts.cache = Some(Cache { dir, threads });
            opts.session_wanted = session_wanted;
        }
        let c = check_modules(&roots, &mut over(inner, trees), opts).expect("it opens");
        (c.modules.iter())
            .map(|m| {
                let from_cache = matches!(m.origin, ModuleOrigin::Artifact { .. });
                (m.name.clone(), wrong(&m.stopped, &m.decls), from_cache)
            })
            .collect()
    })
}

fn of<'h>(held: &'h [Held], name: &str) -> &'h Held {
    let found = held.iter().find(|m| m.0 == name);
    found.unwrap_or_else(|| panic!("{name} is reported"))
}

/// Before a check that is a control: with nothing changed, each module's cached file holds. The record of what was judged (`crate::judged`) is taken out of the cache directory `dir`,
/// since by it a root's file would not be looked at. The checks after the change go by the record that the control leaves, so they try the record too.
fn control(dir: &std::path::Path) {
    super::without_the_record(dir);
}

/// # Panics
/// Unless the module `name` is accepted, and came from the cache or did not, as `cached` says.
fn accepted(held: &[Held], name: &str, cached: bool, when: &str) {
    let (_, wrong, from_cache) = of(held, name);
    let what = "what is wrong with it, and whether it came from the cache";
    let found = (wrong.as_str(), *from_cache);
    assert_eq!(found, ("", cached), "{name} {when}: {what}");
}

/// The names of `files`, and of what was added to `trees` ([`Tree::with`]).
fn tried(trees: &[Tree], files: &[(&str, &str)]) -> Vec<String> {
    (files.iter().map(|(n, _)| n.to_string()))
        .chain(trees.iter().flat_map(|t| t.tried.clone()))
        .collect()
}

/// Try the modules `files`, which are in memory, and those that were added to `trees`, as modules of one graph. `also` is
/// [`Outcome::also`]: for attacks by what is no name of a module, or no path at all, which are rightly told just that.
fn attack(trees: Vec<Tree>, files: &[(&str, &str)], also: &'static [&'static str]) {
    let roots = tried(&trees, files);
    let held = check(Files::memory(files), trees, roots.clone(), None);
    let mut outcome = Outcome {
        also,
        ..Default::default()
    };
    outcome.note_held(&held, &roots);
    outcome.end("");
}

/// Try each of `files` alone, as the one text of a check ([`check_with`]), not as a module of a graph.
fn attack_alone(trees: &[Tree], files: &[(&str, &str)]) {
    let mut outcome = Outcome::default();
    for (name, text) in files {
        let (trees, module, text) = (trees.to_vec(), name.to_string(), text.to_string());
        let wrong = antt_terms::with_large_stack(move |stack| {
            let mut resolve = over(Box::new(MemoryModules(Map::default())), trees);
            let c = check_with(&text, &module, &mut resolve, CheckOptions::on(stack));
            wrong(&c.stopped, &c.decls)
        });
        outcome.note(name, &wrong);
    }
    outcome.end("");
}

const TT: &str = "pub t : Type 1\nt = Type 0\n";

const HID: &str = "\
pub data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

pub secret : ℕ
secret = suc zero

unfoldable pub loose : ℕ
loose = suc zero
";

const A: &str = "\
from P.Hid use secret
use P.Hid as H

pub data Col : Type 0 where
  red : Col
  blue : Col

data PrivT : Type 0 where
  pc : PrivT

pub PT : Type 0
PT = PrivT

hid : Col
hid = red

pub shut : Col
shut = red

abbrev pub IsRed : Type 0
IsRed = Id Col shut red

unfoldable pub wide : Col
wide = red

unfoldable hidwide : Col
hidwide = red

pub record Rec : Type 0 where
  pub openf : Col
  privf : Col

pub mk : Rec
mk = record { openf = red; privf = blue }

record PrivR : Type 0 where
  pub pf : Col

pub lem : IsRed
unfolding shut
lem = refl

privlem : IsRed
unfolding shut
privlem = refl

ruleset hidrs = lem

pub ruleset openrs = lem
";

/// `P.Hid` ([`HID`]) is private to `P`. `P.A` ([`A`]) is open and has private rows (names of its table), and `P.A.In` is private to
/// it. `P.Pass`, a text, and `P.PassD`, which is filled, pass on `pub` rows that they may name, which is lawful. What they pass on
/// stays shut: only its own module and the modules below it can unfold it.
fn p() -> Tree {
    let below = vec![
        text("P.Hid", HID).private(),
        text("P.Hid.Deep", TT),
        text("P.A", A),
        text("P.A.In", TT).private(),
        text(
            "P.Pass",
            "pub from P.Hid use secret, ℕ, suc, zero\npub from P.A use shut\n",
        ),
        built(
            "P.PassD",
            &[],
            &[
                ("pub", "P.Hid.secret", ""),
                ("pub", "P.A.shut", ""),
                ("", "P.Hid", "H"),
                ("", "P.A.wide", ""),
            ],
            &[("own", "private"), ("ownabs", "abstract")],
        ),
        text("P.B", TT),
    ];
    Tree::new("P", below)
}

/// Modules outside the tree of [`p`]. The rows `P` write a whole path with no line that names the module, or go on from a module's name to a
/// child of it (`A.In.t`): both roads lead into a plug-in's module.
const OUTSIDE: &[(&str, &str)] = &[
    (
        "Fine1",
        "from P.A use Col, mk, IsRed, lem\nx : Col\nx = mk.openf\n\ny : IsRed\ny = lem\n",
    ),
    (
        "Fine2",
        "from P.A use Col, red, wide\nx : Id Col wide red\nunfolding wide\nx = refl\n",
    ),
    (
        "Fine3",
        "from P.Pass use secret, ℕ, suc\nx : ℕ\nx = suc secret\n",
    ),
    ("Fine4", "from P.PassD use secret, shut\n"),
    ("Fine5", "from P.A use Col\nx : Col\nx = P.A.shut\n"),
    (
        "Fine6",
        "from P.A use IsRed, openrs\nx : IsRed\nx = search openrs\n",
    ),
    (
        "Fine7",
        "use P.A\nfrom P.A use Col\nf : Col → Col\nf A.red = P.A.Col.blue\nf P.A.Col.blue = A.red\n",
    ),
    // U: a `use` line names a private module, or goes through one.
    ("U1", "from P.Hid use secret\n"),
    ("U2", "from P use Hid\n"),
    ("U3", "from P use Hid.secret\n"),
    ("U4", "from P.A.In use t\n"),
    ("U5", "from P.Hid.Deep use t\n"),
    ("U6", "from package.P.Hid use secret\n"),
    ("U7", "from P.«Hid» use secret\n"),
    // R: a `use` line names a private row of a module that is open.
    ("R1", "from P.A use hid\n"),
    ("R2", "from P.A use H\n"),
    ("R3", "from P.A.H use secret\n"),
    ("R4", "from P.A use secret\n"),
    ("R5", "from P.A use PrivT\n"),
    ("R6", "from P.A use pc\n"),
    ("R7", "from P.A use PrivR\n"),
    ("R8", "from P.A use Rec.privf\n"),
    ("R9", "from P.A use «hid»\n"),
    ("R10", "from P.A use hidwide\n"),
    ("R11", "from P.PassD use own\n"),
    ("R12", "from P.PassD use H\n"),
    ("R13", "from P.PassD use wide\n"),
    // Q: a term or a pattern goes to a private row through the module's name.
    ("Q1", "use P.A\nfrom P.A use Col\nx : Col\nx = A.hid\n"),
    ("Q2", "use P.A\nx : A.H.ℕ\nx = A.H.secret\n"),
    ("Q3", "use P.A\nx : Type 0\nx = A.PrivT\n"),
    ("Q4", "use P.PassD as D\nx : Type 1\nx = D.own\n"),
    (
        "Q5",
        "use P.A\nfrom P.A use PT, Col, red\nf : PT → Col\nf A.pc = red\n",
    ),
    // W: it goes to one by a whole path, beside a line that names the module.
    ("W1", "from P.A use Col\nx : Col\nx = P.A.hid\n"),
    ("W2", "from P.A use Col\nx : Type 0\nx = P.A.H.ℕ\n"),
    (
        "W3",
        "from P.A use Col\nx : Type 0\nx = package.P.A.PrivT\n",
    ),
    (
        "W4",
        "from P.A use PT, Col, red\nf : PT → Col\nf P.A.PrivT.pc = red\n",
    ),
    // P: it goes to a private module or row by a path, with no line that names the module.
    ("FineP1", "x : P.A.Col\nx = P.A.red\n"),
    ("FineP2", "use P.Pass\nx : Pass.ℕ\nx = P.Pass.secret\n"),
    ("P1", "x : Type 0\nx = P.Hid.ℕ\n"),
    ("P2", "x : Type 1\nx = P.A.In.t\n"),
    ("P3", "x : Type 1\nx = P.Hid.Deep.t\n"),
    ("P4", "x : Type 1\nx = package.P.Hid.Deep.t\n"),
    ("P5", "use P.A\nx : Type 1\nx = A.In.t\n"),
    ("P6", "x : P.A.Col\nx = P.A.hid\n"),
    ("P7", "x : Type 0\nx = P.A.H.ℕ\n"),
    ("P8", "x : Type 0\nx = P.A.PrivT\n"),
    ("P9", "x : P.A.IsRed\nunfolding P.A.shut\nx = refl\n"),
    ("P10", "f : P.A.PT → P.A.Col\nf P.A.PrivT.pc = P.A.red\n"),
    // F: a definition that came shut is unfolded, or the right to unfold it is claimed.
    (
        "F1",
        "from P.A use IsRed, shut\nx : IsRed\nunfolding shut\nx = refl\n",
    ),
    (
        "F2",
        "from P.A use IsRed, shut\nx : IsRed\nx = unfold shut in refl\n",
    ),
    (
        "F3",
        "from P.A use IsRed\nfrom P.Pass use shut\nx : IsRed\nunfolding shut\nx = refl\n",
    ),
    (
        "F4",
        "from P.A use IsRed\nfrom P.PassD use shut\nx : IsRed\nunfolding shut\nx = refl\n",
    ),
    ("F5", "unfoldable from P.A use shut\n"),
    (
        "F6",
        "from P.Pass use secret, ℕ, suc, zero\nx : Id ℕ secret (suc zero)\nunfolding secret\nx = refl\n",
    ),
    (
        "F7",
        "from P.PassD use ownabs\nx : Id (Type 1) ownabs (Type 0)\nunfolding ownabs\nx = refl\n",
    ),
    (
        "F8",
        "from P.A use IsRed, shut\nx : IsRed\nunfolding P.A.shut\nx = refl\n",
    ),
    (
        "F9",
        "from P.A use IsRed, lem\nx : IsRed\nunfolding lem\nx = refl\n",
    ),
    (
        "F10",
        "from P.A use Col, IsRed, shut\nx : (f : Col → Col) (e : (c : Col) (i : 𝕀) → Col [ i = 0 ↦ f c | i = 1 ↦ c ]) → IsRed\nx f e = simp (e, shut) refl\n",
    ),
    // D: a private field is projected, or a value is made of a record that has one.
    ("D1", "from P.A use Col, mk\nx : Col\nx = mk.privf\n"),
    (
        "D2",
        "from P.A use Col, red, Rec\nx : Rec\nx = record { openf = red; privf = red }\n",
    ),
    // T: a tactic or a ruleset is given a private lemma, or a private ruleset is named.
    (
        "T1",
        "use P.A\nfrom P.A use IsRed\nx : IsRed\nx = search A.privlem\n",
    ),
    (
        "T2",
        "use P.A\nfrom P.A use IsRed\nx : IsRed\nx = simp A.privlem refl\n",
    ),
    ("T3", "use P.A\nruleset rs = (A.privlem)\n"),
    ("T4", "from P.A use hidrs\n"),
    (
        "T5",
        "use P.A\nfrom P.A use IsRed\nx : IsRed\nx = search A.hidrs\n",
    ),
];

#[test]
fn an_outsider_reaches_nothing_private() {
    attack(vec![p()], OUTSIDE, &[]);
}

#[test]
fn an_outsider_that_is_the_checked_text_reaches_nothing_private() {
    attack_alone(&[p()], OUTSIDE);
}

/// `Y.E` has a child, and its plug-in makes no text for it. A name behind it is told the plug-in's reason, by a path as by a `use` line (by a
/// path it was told what a misspelled path is told).
#[test]
fn a_name_behind_a_module_that_its_plug_in_does_not_make_is_told_the_plug_ins_reason() {
    let y = Tree::new("Y", vec![node("Y.E"), text("Y.E.Kid", TT)]);
    let files = [
        ("ByAPath", "a : Type 1\na = Y.E.x\n"),
        ("ByALine", "from Y.E use x\n"),
    ];
    let roots = strings(&["ByAPath", "ByALine"]);
    let held = check(Files::memory(&files), vec![y], roots.clone(), None);
    for name in &roots {
        let said = &of(&held, name).1;
        assert!(
            said.contains("the plug-in makes no `Y.E`"),
            "{name}: {said}"
        );
    }
}

/// [`p`] with attacks among its own modules. The `X` stand beside `P.A` and `P.Hid`: they may name `P.Hid` but not pass it on, and
/// are outsiders to `P.A`. The `Y` stand below `P.A`: they may name its private rows but not pass them on.
fn inside() -> Tree {
    p().with(vec![
        text("P.X1", "pub use P.Hid as H\n"),
        text("P.X2", "pub from P use Hid\n"),
        text("P.X3", "use P.Hid as H\npub use P.Hid as H\n"),
        text("P.X4", "pub from P use Hid.secret, Hid\n"),
        text("P.X5", "pub use P.A.In\n"),
        text("P.X6", "from P.A use hid\n"),
        text("P.X7", "from P.A use Col\nx : Col\nx = P.A.hid\n"),
        text("P.X8", "unfoldable pub from P.A use shut\n"),
        text("P.X9", "unfoldable pub from P.Hid use secret\n"),
        text("P.FineDeep", "pub use P.Hid.Deep\n"),
        text(
            "P.FineAlias",
            "use P.Hid as H\n\nabbrev pub n : Type 0\nn = H.ℕ\n",
        ),
        text(
            "P.FineLoose",
            "unfoldable pub from P.Hid use loose\npub from P.Hid use ℕ, suc, zero\n",
        ),
        text("P.A.Y1", "pub from P.A use hid\n"),
        text("P.A.Y2", "pub from P.A use H\n"),
        text("P.A.Y3", "pub from P.A use PrivT\n"),
        text("P.A.Y4", "pub from P.A use PrivT.pc\n"),
        text("P.A.Y5", "pub from P.A use Rec.privf\n"),
        text("P.A.Y6", "pub use P.A.In\n"),
        text("P.A.Y7", "from P.A use hid\npub from P.A use hid\n"),
        text("P.A.Y8", "unfoldable pub from P.A use hidwide\n"),
        // (it may unfold `shut` only for where it stands, which is no right to pass on)
        text("P.A.Y9", "unfoldable pub from P.A use shut\n"),
        text("P.A.FineShut", "pub from P.A use shut\n"),
        text("P.A.FineOwn", "from P.A use hid\nuse P.A.In\n"),
        text("P.A.FineVia", "pub from P.A use H.secret as viaH\n"),
    ])
}

/// Modules outside the tree of [`inside`], which go through its controls. One that imported a refused module would be refused for that,
/// and try nothing.
const AFTER_INSIDE: &[(&str, &str)] = &[
    (
        "N1",
        "from P.A use IsRed\nfrom P.A.FineShut use shut\nx : IsRed\nunfolding shut\nx = refl\n",
    ),
    ("N2", "from P.A.FineOwn use hid\n"),
    ("N3", "from P.A.FineOwn use In\n"),
    ("N4", "from P.A.FineOwn.In use t\n"),
    ("N5", "use P.A.FineOwn\nx : Type 1\nx = FineOwn.In.t\n"),
    ("N6", "from P.FineAlias use H\n"),
    ("N7", "from P.FineAlias.H use secret\n"),
    ("Fine1", "from P.FineDeep.Deep use t\n"),
    (
        "Fine2",
        "from P.FineLoose use loose, ℕ, suc, zero\nx : Id ℕ loose (suc zero)\nunfolding loose\nx = refl\n",
    ),
    ("Fine3", "from P.A.FineVia use viaH\n"),
];

#[test]
fn a_module_of_the_tree_passes_on_nothing_private() {
    attack(vec![inside()], AFTER_INSIDE, &[]);
}

#[test]
fn the_checked_text_gets_nothing_private_through_a_module_of_the_tree() {
    attack_alone(&[inside()], AFTER_INSIDE);
}

/// The host gives the checked text its name, so the text stands below what that name is below, name by name: `P.AEvil` is not below
/// `P.A`. The name is not held to the children that the plug-in states.
#[test]
fn the_text_that_is_checked_stands_where_its_name_says() {
    attack_alone(
        &[p()],
        &[
            ("P.Fine", "from P.Hid use secret\n"),
            ("P.Hid.Fine", "from P.Hid use secret\n"),
            ("P.A.Fine", "from P.A use hid\n"),
            ("P.B", "from P.A use hid\n"),
            ("P.AEvil", "from P.A use hid\n"),
            ("PEvil", "from P.Hid use secret\n"),
        ],
    );
}

/// An entry that a host opens stands below what its name is below, as a checked text does. Each row says what each import line
/// gave: `-` refused, `pub` the `pub` rows, `all` every row.
#[test]
fn an_entry_stands_where_its_name_says() {
    const MODULES: [&str; 4] = ["P.Hid", "P.Hid.Deep", "P.A", "P.A.In"];
    for (host, expected) in [
        ("Host", ["-", "-", "pub", "-"]),
        ("PEvil", ["-", "-", "pub", "-"]),
        ("P", ["pub", "pub", "pub", "-"]),
        ("P.Evil", ["pub", "pub", "pub", "-"]),
        ("P.AEvil", ["pub", "pub", "pub", "-"]),
        ("P.Hid.Evil", ["all", "pub", "pub", "-"]),
        ("P.A.Evil", ["pub", "pub", "all", "pub"]),
        ("P.A.In.Evil", ["pub", "pub", "all", "all"]),
    ] {
        let given = antt_terms::with_large_stack(move |stack| {
            let lines = MODULES.map(|module| ImportLine {
                module: module.to_string(),
                at: Span::default(),
            });
            let mut resolve = over(Box::new(MemoryModules(Map::default())), vec![p()]);
            let opened = Entry::open(host, &lines, &mut resolve, CheckOptions::on(stack));
            let opened = opened.unwrap_or_else(|_| panic!("the session opens"));
            MODULES.map(|module| match opened.import(module).expect("a line") {
                Err(_) => "-",
                Ok(table) if table.whole => "all",
                Ok(_) => "pub",
            })
        });
        assert_eq!(given, expected, "{host}: {MODULES:?}");
    }
}

/// A `use` line that is handed over as data is read as a text's is, so the attacks of [`inside`] are not tried again
/// as data.
#[test]
fn a_stated_import_and_another_root_reach_nothing_private() {
    let p = p().with(vec![
        // I: an import is stated, alone or beside a line.
        built("P.I1", &["P.A.In"], &[], &[]),
        built("P.I2", &["P.Hid"], &[("pub", "P.Hid", "H")], &[]),
        built("P.I3", &["P.A.In"], &[("", "P.A.In.t", "")], &[]),
        built("P.I4", &["P.A"], &[("", "P.A.hid", "")], &[]),
        built("P.Fine", &["P.Hid"], &[("", "P.Hid", "H")], &[]),
    ]);
    // Another plug-in's root: texts, stated imports, lines. `Q.P.Hid.Evil` ends like a module below `P.Hid`.
    let q = Tree::new("Q", vec![node("Q.P"), text("Q.P.Hid", "")]).with(vec![
        text("Q.T1", "from P.Hid use secret\n"),
        text("Q.T2", "from P.A use hid\n"),
        built("Q.I1", &["P.Hid"], &[], &[]),
        built("Q.I2", &["P.Hid.Deep"], &[], &[]),
        built("Q.L1", &[], &[("pub", "P.Hid.secret", "")], &[]),
        built("Q.L2", &[], &[("pub", "P.A.hid", "")], &[]),
        built("Q.L3", &[], &[("", "P.Hid.Deep.t", "")], &[]),
        text("Q.P.Hid.Evil", "from P.Hid use secret\n"),
    ]);
    attack(vec![p, q], &[], &[]);
}

/// A `use` line given as data can say whether it brings a module or an item. `F.Lib` passes on an item `K` and a module `K`. A line that says
/// which it brings passes on that row alone, and one that does not say passes on both. A line whose path ends at nothing of its form is refused. A line that comes to say its form
/// makes another module of the one that states it: no cached file outlives that.
#[test]
fn a_line_given_as_data_brings_what_its_form_says() {
    let world = |marks: &str| {
        Tree::new(
            "F",
            vec![
                text("F.A", "abbrev pub K : Type 1\nK = Type 0\n"),
                text("F.Code", "abbrev pub routine : Type 1\nroutine = Type 0\n"),
                text("F.Laws", "pub use F.Code as K\n"),
                text("F.Lib", "pub from F.A use K\npub use F.Laws.K\n"),
                text("F.Shy", "from F.A use K\npub use F.Laws.K\n"),
                built("F.Face", &[], &[(marks, "F.Lib.K", "")], &[]),
                text(
                    "F.Module",
                    "from F.Face.K use routine\n\nx : Type 1\nx = routine\n",
                ),
                text("F.Item", "from F.Face use K\n\nx : Type 1\nx = K\n"),
            ],
        )
    };
    let roots = strings(&["F.Face", "F.Module", "F.Item"]);
    let rows = [
        ("pub", true, true),
        ("pub as-item", false, true),
        ("pub as-module", true, false),
    ];
    let holds = |held: &[Held], (marks, module, item): (&str, bool, bool), when: &str| {
        assert_eq!(of(held, "F.Face").1, "", "{marks} {when}");
        let got = ["F.Module", "F.Item"].map(|reader| of(held, reader).1.is_empty());
        assert_eq!(got, [module, item], "{marks} {when}: {held:?}");
    };
    for row in rows {
        let held = check(Files::memory(&[]), vec![world(row.0)], roots.clone(), None);
        holds(&held, row, "with no cache");
    }
    for way in WAYS {
        let dir = TempDir::new(&format!("form-{}-{}", way.0, way.1));
        for row in rows.into_iter().chain(rows) {
            let cache = Some((dir.0.clone(), way));
            let held = check(Files::memory(&[]), vec![world(row.0)], roots.clone(), cache);
            holds(&held, row, &said(way));
        }
    }
    // (one module by two lines is one row, `pub` if either line is, whichever stands first)
    for lines in [
        [
            ("as-module", "F.Lib.K", ""),
            ("pub as-module", "F.Lib.K", ""),
        ],
        [
            ("pub as-module", "F.Lib.K", ""),
            ("as-module", "F.Lib.K", ""),
        ],
    ] {
        let mut tree = world("pub");
        *tree.at("F.Face") = built("F.Face", &[], &lines, &[]);
        let roots = strings(&["F.Face", "F.Module"]);
        let held = check(Files::memory(&[]), vec![tree], roots, None);
        assert_eq!(of(&held, "F.Module").1, "", "{lines:?}");
    }
    // what has nothing of the line's form: a row that denotes a module, a module by its own path, an item
    for (marks, path, says) in [
        (
            "as-item",
            "F.Laws.K",
            "`F.Laws.K` is a module, and `F.Laws` has no item of that name: this `use` line is given as one that brings an item (`LeafForm::Item`). To bring the module, give it as `LeafForm::Module`",
        ),
        (
            "as-item",
            "F.Code",
            "`F.Code` is a module, and no item has that path: this `use` line is given as one that brings an item (`LeafForm::Item`). To bring the module, give it as `LeafForm::Module`",
        ),
        (
            "as-module",
            "F.A.K",
            "`F.A.K` is an item and no module: this `use` line is given as one that brings a module (`LeafForm::Module`). To bring the item, give it as `LeafForm::Item`",
        ),
        // (what is nothing at all, and an item that is private beside a module that is not, are told as ever)
        ("as-item", "Nope.K", "module `Nope.K`: not found"),
        ("as-item", "F.Shy.K", "it is private to"),
    ] {
        let mut tree = world("pub");
        *tree.at("F.Face") = built("F.Face", &[], &[(marks, path, "")], &[]);
        let held = check(Files::memory(&[]), vec![tree], strings(&["F.Face"]), None);
        let wrong = &of(&held, "F.Face").1;
        assert!(wrong.contains(says), "{marks} {path}: {wrong}");
    }
    // the first two as data (`crate::matter::scope`)
    for (path, whole, in_the_table_of) in [
        ("F.Laws.K", "F.Code", Some("F.Laws")),
        ("F.Code", "F.Code", None),
    ] {
        let mut tree = world("pub");
        *tree.at("F.Face") = built("F.Face", &[], &[("as-item", path, "")], &[]);
        antt_terms::with_large_stack(move |stack| {
            use crate::matter::Matter;
            use crate::matter::scope::{Finding, ToBringTheModule};
            let inner: Box<Resolve<'_>> = Box::new(MemoryModules(Map::default()));
            let (roots, opts) = (strings(&["F.Face"]), CheckOptions::on(stack));
            let c = check_modules(&roots, &mut over(inner, vec![tree]), opts).expect("it opens");
            let face = (c.modules.iter().find(|m| m.name == "F.Face")).expect("it is reported");
            let e = face.stopped.as_ref().expect("it stopped");
            let Some(Matter::Scope(finding)) = e.message.matter() else {
                panic!("no matter: {}", e.words())
            };
            let Finding::EndsAtAModule {
                path: ends_at,
                table,
                instead: ToBringTheModule::GiveItAsAModule,
            } = &**finding
            else {
                panic!("{finding:?}")
            };
            assert_eq!(
                (ends_at.0.whole(), ends_at.0.spelled()),
                (Some(whole), path)
            );
            assert_eq!(
                table.as_ref().map(|t| (t.0.whole(), t.0.spelled())),
                in_the_table_of.map(|t| (Some(t), t))
            );
        });
    }
    // the third of these as data: a line that is given as data is told of no line to write
    let mut tree = world("pub");
    *tree.at("F.Face") = built("F.Face", &[], &[("pub as-module", "F.A.K", "")], &[]);
    antt_terms::with_large_stack(move |stack| {
        use crate::matter::Matter;
        use crate::matter::scope::{Came, Finding, ToBring};
        let inner: Box<Resolve<'_>> = Box::new(MemoryModules(Map::default()));
        let (roots, opts) = (strings(&["F.Face"]), CheckOptions::on(stack));
        let c = check_modules(&roots, &mut over(inner, vec![tree]), opts).expect("it opens");
        let face = (c.modules.iter().find(|m| m.name == "F.Face")).expect("it is reported");
        let e = face.stopped.as_ref().expect("it stopped");
        let Some(Matter::Scope(finding)) = e.message.matter() else {
            panic!("no matter: {}", e.words())
        };
        let Finding::EndsAtNoModule { leaf, write } = &**finding else {
            panic!("{finding:?}")
        };
        assert_eq!(
            (write, &leaf.came, &leaf.to_bring, leaf.public),
            (&None, &Came::AsData, &Some(ToBring::AModule), true)
        );
        assert_eq!(
            (leaf.taken_from.0.whole(), leaf.name.whole()),
            (Some("F.A"), Some("F.A.K"))
        );
        assert_eq!(
            e.message.finding(),
            "`F.A.K` is an item and no module: this `use` line is given as one that brings a module (`LeafForm::Module`). To bring the item, give it as `LeafForm::Item`"
        );
    });
    // a name that a child of the module has: the finding says whether the plug-in gives that child, or a `mod` line of the text declares it
    for (made, given) in [
        (text("F.G", "from F.A use K as kid\n"), true),
        (file("F.G", "mod kid\nfrom F.A use K as kid\n"), false),
    ] {
        let a = text("F.A", "abbrev pub K : Type 1\nK = Type 0\n");
        let tree = Tree::new("F", vec![a, made, text("F.G.kid", "")]);
        antt_terms::with_large_stack(move |stack| {
            use crate::matter::Matter;
            use crate::matter::scope::Finding;
            let inner: Box<Resolve<'_>> = Box::new(MemoryModules(Map::default()));
            let (roots, opts) = (strings(&["F.G"]), CheckOptions::on(stack));
            let c = check_modules(&roots, &mut over(inner, vec![tree]), opts).expect("it opens");
            let g = (c.modules.iter().find(|m| m.name == "F.G")).expect("it is reported");
            let e = g.stopped.as_ref().expect("it stopped");
            let Some(Matter::Scope(finding)) = e.message.matter() else {
                panic!("no matter: {}", e.words())
            };
            let Finding::UnderAChildsName { given: says, .. } = &**finding else {
                panic!("{finding:?}")
            };
            assert_eq!(*says, given);
        });
    }
}

/// A name in the braces of a tree that a host gives with a term is an item, as on a file's `use` line. `F.Lib` passes on an item and a
/// module under `K`, and under `Unit`, which the prelude has too; a module alone under `Only`, and under `Dec`, which is a type of the prelude's.
#[test]
fn a_name_in_the_braces_of_a_tree_that_comes_with_a_term_is_an_item() {
    let on = |name: &str, module: &str, items: &[&str], ty: &str, body: &str| {
        guest(name, &[module], &[(module, items)], ty, body)
    };
    let tree = Tree::new(
        "F",
        vec![
            text(
                "F.A",
                "pub data K : Type 0 where\n  k : K\n\npub data Unit : Type 0 where\n  one : Unit\n",
            ),
            text("F.Code", "from F.A use K, k\n\npub routine : K\nroutine = k\n"),
            text("F.More", "from F.A use K, k\n\npub more : K\nmore = k\n"),
            text("F.Only", "from F.A use K, k\n\npub lone : K\nlone = k\n"),
            text("F.Extra", "from F.A use K, k\n\npub extra : K\nextra = k\n"),
            text(
                "F.Lib",
                "pub from F.A use K, k, Unit, one\npub use F.Code as K\npub use F.More as Unit\npub use F.Only\npub use F.Extra as Dec\n",
            ),
            text("F.Shy", "from F.A use K\npub use F.Code as K\n"),
            text("F.Deep", "pub use F.Lib\n"),
            // (a pair whose name needs an escape; `routine` is a constructor of the type, and a definition of the module's that computes to the other one)
            text(
                "F.E",
                "pub data a_b : Type 0 where\n  ab : a_b\n  routine : a_b\n",
            ),
            text(
                "F.Ecode",
                "from F.E use a_b, ab\n\nabbrev pub routine : a_b\nroutine = ab\n",
            ),
            text("F.Esc", "pub from F.E use a_b, ab\npub use F.Ecode as a_b\n"),
            text(
                "F.Pick",
                "from F.A use K, Unit\nfrom F.E use a_b, ab, routine\n\nabbrev pub pick : a_b → Type 0\npick ab = K\npick routine = Unit\n",
            ),
        ],
    )
    .with(vec![
        // the item comes: `k` is of the data type, and `one` of no record of the prelude's
        on("F.Pair", "F.Lib", &["K", "k"], "K", "k"),
        on("F.Prelude", "F.Lib", &["Unit", "one"], "Unit", "one"),
        on("F.Renamed", "F.Lib", &["K as L", "k"], "L", "k"),
        on("F.Through", "F.Deep", &["Lib.K", "Lib.k"], "K", "k"),
        // and the module does not
        on("F.NoModule", "F.Lib", &["K"], "K", "K.routine"),
        // (so under a name that needs an escape)
        on("F.Escaped", "F.Esc", &["a_b"], "a_b", "a_b.routine"),
        guest(
            "F.EscapedMember",
            &["F.Esc", "F.Pick", "F.A"],
            &[("F.Esc", &["a_b"]), ("F.Pick", &["pick"]), ("F.A", &["one"])],
            "pick a_b.routine",
            "one",
        ),
        // the whole path of the module that a leaf names is read, and leads on through the module's row
        on("F.Qualified", "F.Lib", &["K"], "K", "F.Lib.k"),
        on("F.Behind", "F.Lib", &["K"], "K", "F.Lib.K.routine"),
        // a module and no item; and what the module has, by a path through it
        on("F.Module", "F.Lib", &["Only"], "Type 1", "Type 0"),
        on("F.Listed", "F.Lib", &["K", "Only.lone"], "K", "lone"),
        // (so under a name that the prelude gives a type)
        on("F.LikeAType", "F.Lib", &["Dec"], "Type 1", "Type 0"),
        // (and where an earlier leaf has given that module its name)
        guest(
            "F.NamedBefore",
            &["F.Only", "F.Lib"],
            &[("F.Only", &[]), ("F.Lib", &["Only"])],
            "Type 1",
            "Type 0",
        ),
        // an item may share its characters with another leaf's name for a module, with the marks of an escape or without, in either order
        guest(
            "F.UnderAModulesName",
            &["F.Ecode", "F.E"],
            &[("F.Ecode as a_b", &[]), ("F.E", &["a_b"])],
            "Type 1",
            "Type 0",
        ),
        guest(
            "F.LikeAListedName",
            &["F.E", "F.Ecode"],
            &[("F.E", &["a_b"]), ("F.Ecode as a_b", &[])],
            "Type 1",
            "Type 0",
        ),
        // (beside an item that is there and private, the refusal is that of a private name)
        on("F.Private", "F.Shy", &["K"], "Type 1", "Type 0"),
    ]);
    let roots = tree.tried.clone();
    let held = check(Files::memory(&[]), vec![tree.clone()], roots, None);
    let rows = [
        ("F.Pair", ""),
        ("F.Prelude", ""),
        ("F.Renamed", ""),
        ("F.Through", ""),
        (
            "F.NoModule",
            "`K.routine`: data type `K` has no constructor `routine`",
        ),
        ("F.Escaped", ""),
        ("F.EscapedMember", ""),
        ("F.Qualified", ""),
        ("F.Behind", ""),
        (
            "F.Module",
            "`F.Lib.Only` is a module, and a name in a list is an item: a module is brought by a line of its own. Write `use F.Lib.Only`",
        ),
        ("F.Listed", ""),
        (
            "F.NamedBefore",
            "`F.Lib.Only` is a module, and a name in a list is an item: a module is brought by a line of its own. Write `use F.Lib.Only`",
        ),
        (
            "F.LikeAType",
            "`F.Lib.Dec` is a module, and a name in a list is an item: a module is brought by a line of its own. Write `use F.Lib.Dec`",
        ),
        ("F.UnderAModulesName", ""),
        ("F.LikeAListedName", ""),
        (
            "F.Private",
            "module `F.Shy` has no `K` that can be named from here: it is private to",
        ),
    ];
    // (of a refusal, how it begins)
    let found = rows.map(|(name, says)| match &*of(&held, name).1 {
        wrong if !says.is_empty() && wrong.starts_with(says) => (name, says),
        wrong => (name, wrong),
    });
    assert_eq!(found, rows);
    // a finding at such a leaf says what the name is to bring
    antt_terms::with_large_stack(move |stack| {
        use crate::matter::Matter;
        use crate::matter::scope::{Came, Finding, ToBring, ToBringTheModule};
        let inner: Box<Resolve<'_>> = Box::new(MemoryModules(Map::default()));
        let (roots, opts) = (strings(&["F.Private", "F.Module"]), CheckOptions::on(stack));
        let c = check_modules(&roots, &mut over(inner, vec![tree]), opts).expect("it opens");
        // (a name in braces that ends at a module)
        let listing = (c.modules.iter().find(|m| m.name == "F.Module")).expect("it is reported");
        let e = (listing.stopped.as_ref())
            .or_else(|| listing.decls.iter().find_map(|d| d.errors.first()))
            .expect("it is refused");
        let Some(Matter::Scope(finding)) = e.message.matter() else {
            panic!("no matter: {}", e.words())
        };
        let Finding::EndsAtAModule {
            path,
            table,
            instead: ToBringTheModule::Write { write, .. },
        } = &**finding
        else {
            panic!("{finding:?}")
        };
        assert_eq!(
            (path.0.whole(), path.0.spelled(), &*write.path),
            (Some("F.Only"), "F.Lib.Only", "F.Lib.Only")
        );
        let table = table.as_ref().expect("the path ends at a row");
        assert_eq!(
            (table.0.whole(), table.0.spelled()),
            (Some("F.Lib"), "F.Lib")
        );
        let private = (c.modules.iter().find(|m| m.name == "F.Private")).expect("it is reported");
        let e = private.stopped.as_ref().expect("it stopped");
        let Some(Matter::Scope(finding)) = e.message.matter() else {
            panic!("no matter: {}", e.words())
        };
        let Finding::NoSuchName { leaf, .. } = &**finding else {
            panic!("{finding:?}")
        };
        assert_eq!(
            (&leaf.came, &leaf.to_bring),
            (&Came::Written, &Some(ToBring::AnItem))
        );
    });
}

/// One thing under one name, where the item stands in marks: a filled module and a text under a plug-in's root are refused it as they are a plain one. What a filled
/// module declares, beside a module that a stated line brings and beside a child that is given; and what a text brings, beside a child that is given.
#[test]
fn a_host_is_refused_an_item_in_marks_beside_a_module_of_its_characters() {
    let tree = Tree::new(
        "F",
        vec![
            text("F.Code", "abbrev pub free : Type 1\nfree = Type 0\n"),
            text("F.E", "pub data a_b : Type 0 where\n  ab : a_b\n"),
        ],
    )
    .with(vec![
        built(
            "F.Declares",
            &[],
            &[("as-module", "F.Code", "a_b")],
            &[("a_b", "")],
        ),
        built("F.Parent", &[], &[], &[("a_b", "")]),
        text("F.Parent.a_b", ""),
        text("F.Brings", "from F.E use a_b\n"),
        text("F.Brings.a_b", ""),
    ]);
    let roots = tree.tried.clone();
    let held = check(Files::memory(&[]), vec![tree], roots, None);
    let rows = [
        (
            "F.Declares",
            "`a_b` is already a name of this module (a `use` line brings a module under it)",
        ),
        (
            "F.Parent",
            "`a_b` is already a name of this module (the library has a child module of that name)",
        ),
        (
            "F.Brings",
            "`a_b` is already a name of this module (it has a child module of that name)",
        ),
    ];
    // (of a refusal, how it begins)
    let found = rows.map(|(name, says)| match &*of(&held, name).1 {
        wrong if wrong.starts_with(says) => (name, says),
        wrong => (name, wrong),
    });
    assert_eq!(found, rows);
}

/// How a host's leaves, a module that is filled and a child that is given hold a module's name against an item's, however either is written.
#[test]
fn a_host_is_held_to_names_by_their_characters() {
    let tree = Tree::new(
        "F",
        vec![
            text("F.A", "pub data K : Type 0 where\n  k : K\n"),
            text(
                "F.Code",
                "from F.A use K, k\n\npub routine : K\nroutine = k\n",
            ),
            text("F.E", "pub data a_b : Type 0 where\n  ab : a_b\n"),
        ],
    )
    .with(vec![
        // a name that mixes an escape and a hole may stand beside another leaf's name for a module, in either order, as in a file
        guest(
            "F.MixedAfter",
            &["F.Code", "F.A"],
            &[("F.Code as a_b_c", &[]), ("F.A", &["k as a_b_c"])],
            "Type 1",
            "Type 0",
        ),
        guest(
            "F.MixedBefore",
            &["F.A", "F.Code"],
            &[("F.A", &["k as a_b_c"]), ("F.Code as a_b_c", &[])],
            "Type 1",
            "Type 0",
        ),
        // a module's name is one atom, whatever its characters would be as an operator's name
        guest(
            "F.DigitEscaped",
            &["F.Code", "F.A"],
            &[("F.Code as count_0", &[]), ("F.A", &["K"])],
            "K",
            "count_0.routine",
        ),
        guest(
            "F.TwoHoles",
            &["F.Code", "F.A"],
            &[("F.Code as a__b", &[]), ("F.A", &["K"])],
            "K",
            "a__b.routine",
        ),
        guest(
            "F.AWord",
            &["F.Code", "F.A"],
            &[("F.Code as data_x", &[]), ("F.A", &["K"])],
            "K",
            "data_x.routine",
        ),
        // so too the module's own name, of one segment, with another name and with none
        guest(
            "F.ModuleWord",
            &["count_0"],
            &[("count_0", &[])],
            "Type 1",
            "count_0.x",
        ),
        guest(
            "F.ModuleWordAs",
            &["count_0"],
            &[("count_0 as Z", &[])],
            "Type 1",
            "Z.x",
        ),
        // the leaves of a term's `use` trees go by the file's rule: behind `a_b.` the item's members come first, then the module's names
        ghost(
            "F.LeafMember",
            &["package.F.E.{a_b}", "package.F.Code as a_b"],
            "a_b",
            "a_b.ab",
        ),
        ghost(
            "F.LeafOfTheModule",
            &[
                "package.F.A.{K}",
                "package.F.E.{a_b}",
                "package.F.Code as a_b",
            ],
            "K",
            "a_b.routine",
        ),
        // One thing under one name, where the item stands in marks: refused as a plain one is (`crate::scope::takes_the_name`).
        // What a filled module declares, beside a module that a stated line brings and beside a child that is given
        built(
            "F.Declares",
            &[],
            &[("as-module", "F.Code", "a_b")],
            &[("a_b", "")],
        ),
        built("F.Parent", &[], &[], &[("a_b", "")]),
        text("F.Parent.a_b", ""),
        // what a text brings, beside a child that is given
        text("F.Brings", "from F.E use a_b\n"),
        text("F.Brings.a_b", ""),
    ]);
    let roots = tree.tried.clone();
    // (a root that has a text of its own)
    let digit = Tree {
        root: "count_0".into(),
        mods: vec![text("count_0", "pub x : Type 1\nx = Type 0\n")],
        tried: Vec::new(),
    };
    let held = check(Files::memory(&[]), vec![tree, digit], roots, None);
    let rows = [
        ("F.MixedAfter", ""),
        ("F.MixedBefore", ""),
        ("F.DigitEscaped", ""),
        ("F.TwoHoles", ""),
        ("F.AWord", ""),
        ("F.ModuleWord", ""),
        ("F.ModuleWordAs", ""),
        ("F.LeafMember", ""),
        ("F.LeafOfTheModule", ""),
        (
            "F.Declares",
            "`a_b` is already a name of this module (a `use` line brings a module under it)",
        ),
        (
            "F.Parent",
            "`a_b` is already a name of this module (the library has a child module of that name)",
        ),
        (
            "F.Brings",
            "`a_b` is already a name of this module (it has a child module of that name)",
        ),
    ];
    // (of a refusal, how it begins)
    let found = rows.map(|(name, says)| match &*of(&held, name).1 {
        wrong if !says.is_empty() && wrong.starts_with(says) => (name, says),
        wrong => (name, wrong),
    });
    assert_eq!(found, rows);
}

/// A file whose `use` leaf ends at a spelling is held to all that the table says of that spelling, found or not ([`crate::scope::Asked`]). `F.Lib` passes on a module `K`, and comes
/// to pass on an item `K` too: each reader's cached file goes, whatever the form of its leaf, and a file that asks for another spelling keeps its own.
#[test]
fn a_cached_file_does_not_outlive_an_item_that_comes_beside_a_module() {
    let world = |lib: &str| {
        Tree::new(
            "F",
            vec![
                text(
                    "F.A",
                    "abbrev pub K : Type 1\nK = Type 0\n\nabbrev pub other : Type 1\nother = Type 0\n",
                ),
                text("F.Code", "abbrev pub routine : Type 1\nroutine = Type 0\n"),
                text("F.Lib", lib),
                text("F.Plain", "use F.Lib.K\n\nx : Type 1\nx = K.routine\n"),
                text(
                    "F.Goes",
                    "from F.Lib.K use routine\n\nx : Type 1\nx = routine\n",
                ),
                built("F.Data", &[], &[("pub", "F.Lib.K", "")], &[]),
                text("F.Fine", "from F.Lib use other\n\nx : Type 1\nx = other\n"),
            ],
        )
    };
    let before = "pub use F.Code as K\npub from F.A use other\n";
    let after = "pub use F.Code as K\npub from F.A use other\npub from F.A use K\n";
    let readers = ["F.Plain", "F.Goes", "F.Data"];
    let roots = strings(&["F.Plain", "F.Goes", "F.Data", "F.Fine"]);
    for way in WAYS {
        let dir = TempDir::new(&format!("beside-{}-{}", way.0, way.1));
        let run = |lib: &str| {
            let cache = Some((dir.0.clone(), way));
            check(Files::memory(&[]), vec![world(lib)], roots.clone(), cache)
        };
        for cached in [false, true] {
            control(&dir.0);
            let held = run(before);
            for root in &roots {
                accepted(&held, root, cached, &format!("before, {}", said(way)));
            }
        }
        let held = run(after);
        for reader in readers {
            accepted(&held, reader, false, &format!("after, {}", said(way)));
        }
        accepted(&held, "F.Fine", true, &format!("after, {}", said(way)));
    }
}

/// The library `S` of the tests on the leaves that come with a term: `S.Root` is a text whose `mod` lines are read, `root` its header.
fn specs(root: &str) -> Tree {
    Tree::new(
        "S",
        vec![
            file("S.Root", root),
            text("S.Root.Near", "pub data N : Type 0 where\n  n : N\n"),
            text("S.Root.Hid", "pub data H : Type 0 where\n  h : H\n"),
            text("S.Root.Alias", "pub data T : Type 0 where\n  other : T\n"),
            text(
                "S.Root.Same",
                "pub data Same : Type 0 where\n  same : Same\n\nabbrev pub other : Type 1\nother = Type 0\n",
            ),
            text(
                "S.Root.Mixed",
                "pub data G : Type 0 where\n  g : G\n\ndata W : Type 0 where\n  w : W\n",
            ),
            text(
                "S.Far",
                "pub data T : Type 0 where\n  t : T\n\npub data U : Type 0 where\n  u : U\n",
            ),
            text("S.Other", "pub data O : Type 0 where\n  o : O\n"),
            text("S.Syn", ""),
            file("S.Bad", "pub use S.Nowhere as K\n"),
            file("S.BadInPrivate", "use S.Nowhere as K\n"),
        ],
    )
}

fn library_l() -> Tree {
    Tree::new(
        "L",
        vec![text("L.M", "pub data D : Type 0 where\n  d : D\n")],
    )
}

const ROOT: &str = "pub mod Near\nmod Hid\npub use S.Far as Alias\nuse S.Other as Own\npub from S.Far use T as A\n";

/// A leaf of a `use` tree that comes with a term is read as a file's is, and its first name is a library's. What the module may name goes by where the module
/// itself stands.
#[test]
fn a_leaf_that_comes_with_a_term_is_read_as_a_files_and_begins_at_a_library() {
    let root = format!("{ROOT}pub mod Mixed\npub mod Same\n");
    let tried = vec![
        // a module's items, under a new name too, and the module itself
        ghost("F.Items", &["S.Root.Near.{N, n}"], "N", "n"),
        ghost("F.Renamed", &["S.Root.Near.{N, n as m}"], "N", "m"),
        ghost("F.TheModule", &["S.Root.Near"], "Near.N", "Near.n"),
        ghost("F.TheModuleRenamed", &["S.Root.Near as Q"], "Q.N", "Q.n"),
        // a module that another passes on under a name of its own
        ghost("F.Alias", &["S.Root.Alias.{T, t}"], "T", "t"),
        // an item that a module passes on, and a member behind it: a file's rule on members holds
