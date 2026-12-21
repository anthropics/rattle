// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Parts (`crate::carried`): three libraries, each under a plug-in's root and
//! each checked by a step of its own. `Bb` stands over `Aa`, and `Cc` over `Bb`. The step for `Cc` is handed what the step for
//! `Bb` wrote, and nothing of `Aa`.

use super::below::archive;
use super::nm;
use crate::build::Lhs;
use crate::fmt::FmtScope;
use crate::hash::Map;
use crate::names::NameTable;
use crate::plugin::{
    Bracket, BuiltModule, Filling, Plugin, PluginModule, Plugins, Refusal, Scope, WithPlugins,
};
use crate::session::{
    Below, Cache, CheckOptions, FileBelow, LibraryChecked, MemoryModules, ModuleOrigin, Own,
    check_modules,
};
use crate::span::Span;
use std::path::{Path, PathBuf};
use std::sync::Arc;

/// A library of texts under a plug-in's root. With no texts: a library that the step is not handed.
struct Texts {
    root: &'static str,
    modules: Vec<(&'static str, String)>,
    /// whether a module named `Secret` is stated as a child. (It is always made for whoever has its whole name.)
    secret_stated: bool,
    /// [`Plugin::stands_below`]
    stands_below: bool,
    /// whether a filled definition takes `other` for its body, though its text is the same
    turns: bool,
    /// [`PluginModule::keeps_its_imports`]
    keeps: bool,
    /// what happens elsewhere when the first module is asked for
    meanwhile: std::sync::Mutex<Option<(Meanwhile, PathBuf)>>,
}

/// What another process does in a test's room.
type Meanwhile = fn(&Room);

fn happens(it: Meanwhile, room: PathBuf) {
    it(&std::mem::ManuallyDrop::new(Room(room)));
}

impl Plugin for Texts {
    fn root(&self) -> &str {
        self.root
    }
    fn describe(&self) -> String {
        format!("texts under {}", self.root)
    }
    fn at_hand(&self) -> bool {
        !self.modules.is_empty()
    }
    fn stands_below(&self) -> bool {
        self.stands_below
    }
    fn module(&self, name: &str) -> Result<PluginModule, String> {
        let meanwhile = self.meanwhile.lock().expect("no panic").take();
        (meanwhile.into_iter()).for_each(|(it, room)| happens(it, room));
        let text = (self.modules.iter()).find(|(n, text)| *n == name && text != A_CHILD_ALONE);
        let (_, text) = text.ok_or(format!("no module {name}"))?;
        // (a text that is not filled is the resolver's to give: `step` puts it there)
        let built = match Filled::read(text) {
            None => None,
            Some(filled) => Some(BuiltModule {
                stretches: vec![crate::plugin::Stretch::at_the_margin(
                    text.clone(),
                    crate::span::Handle(0),
                )],
                imports: (filled.imports.iter())
                    .map(|module| crate::plugin::BuiltImport {
                        module: module.to_string(),
                        at: crate::span::Handle(1).into(),
                    })
                    .collect(),
                uses: (filled.uses.iter())
                    .map(|path| {
                        crate::plugin::BuiltUse::new(
                            *path,
                            None,
                            false,
                            false,
                            crate::span::Handle(2),
                        )
                    })
                    .collect(),
                reads: (filled.leaf.iter())
                    .flat_map(|leaf| {
                        let at = Span::new(text.len() - leaf.len(), text.len());
                        let stack = antt_terms::StackBudget::UNLIMITED;
                        crate::plugin::use_tree_at(text, at, stack).expect("a tree")
                    })
                    .collect(),
                ..BuiltModule::default()
            }),
        };
        // (a module named `Syn` lends `⟦◌⟧`, and so does one that is filled with a use of it: [`Plugin::build`] below)
        let lends = name.ends_with(".Syn") || text.starts_with(FILLED) && text.contains('⟦');
        Ok(PluginModule {
            built,
            syntax: Vec::from_iter(lends.then(|| "⟦◌⟧".to_string())),
            identity: String::new(),
            keeps_its_imports: self.keeps,
        })
    }
    fn fill<'t>(
        &self,
        own: &str,
        mut m: Filling<'_, 't>,
        mut names: NameTable<'_, 't>,
    ) -> Result<(), Refusal> {
        let text = m.written(0).to_string();
        let filled = Filled::read(&text).expect("it was read so when the module was supplied");
        let at = Span::new(FILLED.len(), FILLED.len() + filled.name.len());
        let id = |m: &mut Filling<'_, 't>, (module, name): (&str, &str)| {
            m.named(module, &nm(name))[0].global
        };
        if self.turns && filled.name == "stops" {
            return Err(Refusal::new(at, "not today"));
        }
        let mut g = m.builder().group(&[], &[]);
        let ty = g.global(id(&mut m, filled.ty), at);
        let late = (filled.name == "picks").then(|| m.named(filled.body.0, &nm("late")));
        let late = late.and_then(|rows| Some(rows.first()?.global));
        let or_late = filled.or.and_then(|module| {
            if filled.name == "behind" {
                behind(m.import(module).and_then(|it| it.as_ref().ok())?, "late")
            } else if filled.name != "asks" {
                let table = m.import(module).and_then(|it| it.as_ref().ok())?;
                table.names.named("late").first().map(|row| row.global)
            } else {
                m.named(module, &nm("late")).first().map(|row| row.global)
            }
        });
        let or_late = or_late.or_else(|| match filled.name {
            "behind_its_own" => behind(&m.exports(), "late"),
            _ => None,
        });
        let body = match late.filter(|late| m.is_admitted(*late)).or(or_late) {
            _ if let Some(from) = text.find('⟦') => {
                let (syntax, drops) = (format!("{own}.{{syntax ⟦◌⟧}}"), filled.name == "drops");
                let leaves = [&*syntax, filled.body.0];
                let scope = crate::session::entry::GuestScope {
                    uses: super::leaves(&leaves[..1 + usize::from(drops)]),
                    ..Default::default()
                };
                match m.term(&mut names, &mut g, Span::new(from, text.len()), &scope) {
                    Err(_) if drops => g.global(id(&mut m, filled.body), at),
                    read => read?,
                }
            }
            Some(late) => g.global(late, at),
            None if self.turns => g.global(id(&mut m, (filled.body.0, "other")), at),
            None if filled.name == "takes" => {
                let name = if m.takes("Aa.Own") == Some(0) {
                    "other"
                } else {
                    "x"
                };
                g.global(id(&mut m, (filled.body.0, name)), at)
            }
            None if filled.name == "applies" => {
                let o = text.find(".other").expect("that body") + 1;
                let mut uses = super::leaves(&["Aa.Own.{o}"]);
                let zero = antt_terms::level::Level::from_summands(0, &[]);
                uses[0].applied = Some((2, crate::ast::Passes::new(vec![zero])));
                let scope = crate::session::entry::GuestScope {
                    uses,
                    ..Default::default()
                };
                let read = m.term(&mut names, &mut g, Span::new(o, o + 1), &scope);
                read.unwrap_or_else(|_| g.global(id(&mut m, filled.body), at))
            }
            // (antt reads the body as a term, under the leaf)
            None if filled.name == "reads" => {
                let (from, to) = (text.find(" = "), text.find(" by "));
                let term = Span::new(from.expect("a body") + 3, to.expect("a leaf"));
                let scope = crate::session::entry::GuestScope {
                    uses: super::leaves(filled.leaf.as_slice()),
                    ..Default::default()
                };
                m.term(&mut names, &mut g, term, &scope)?
            }
            None => g.global(id(&mut m, filled.body), at),
        };
        g.clause(Lhs::Alias, body, Vec::new(), at);
        if filled.name == "shut" {
            g.set_abstract();
        }
        if filled.name == "walks" {
            m.imports();
        }
        let x = names.name(&nm(filled.name), at)?;
        let came = m.submit(&names, &g.function(x, ty)?);
        let admitted = || came.reports[0].status == crate::session::Status::Admitted;
        assert!(filled.name != "doubts" || !admitted());
        Ok(())
    }
    fn children(&self, name: &str) -> Option<Vec<crate::session::Child>> {
        // (of a library that is not at hand nothing is stated, as by Rattle's plug-in for such a crate)
        if self.modules.is_empty() {
            return None;
        }
        // (the children of a module named `Unstated` are left to its header)
        if name.ends_with(".Unstated") {
            return None;
        }
        let open = self.secret_stated;
        let stated =
            (self.modules.iter().map(|(n, _)| *n)).filter(|n| open || !n.ends_with(".Secret"));
        // (a child named `Hid` is private to its parent and the modules below that)
        let mut children = crate::session::Child::among(stated, name);
        for child in &mut children {
            child.public = child.name != "Hid";
        }
        Some(children)
    }
    /// `⟦M x or K y⟧`: the item `x` of `M`, where `M` has that, and else the item `y` of `K`. With `behind` for `or`, `x` is sought in the modules that `M`'s rows denote.
    /// `⟦a else b⟧`: the term `a`, or `b` if antt refuses that.
    fn build<'t>(
        &self,
        at: &Bracket<'_>,
        cx: &mut Scope<'_, '_, 't>,
    ) -> Result<crate::build::Node, Refusal> {
        if let Some((a, b)) = at.text().split_once(" else ") {
            let (from, to) = (at.body.start as usize, at.body.end as usize);
            let first = cx.term(Span::new(from, from + a.len()));
            return first.or_else(|_| cx.term(Span::new(to - b.len(), to)));
        }
        let words: Vec<&str> = at.text().split_whitespace().collect();
        let [module, name, how @ ("or" | "behind"), other, or_name] = words[..] else {
            return Err(Refusal::new(at.whole, "no such use"));
        };
        let found = match how {
            "or" => cx.export(module, &nm(name)).first().copied(),
            _ => cx.exports(module).and_then(|table| behind(&table, name)),
        };
        let item = found.or_else(|| cx.export(other, &nm(or_name)).first().copied());
        let item = item.ok_or_else(|| Refusal::new(at.whole, "neither"))?;
        Ok(cx.group().global(item, at.whole))
    }
    fn format(&self, at: &Bracket<'_>, _: &mut FmtScope<'_>) -> Result<String, Refusal> {
        Err(Refusal::new(at.whole, "no syntax"))
    }
}

/// The item `name` of a module that a row of `table` denotes, or of one further down.
fn behind(table: &crate::scope::ModuleExports, name: &str) -> Option<crate::ast::GlobalId> {
    table.modules.iter().find_map(|row| {
        let here = row.table.names.named(name).first().map(|it| it.global);
        here.or_else(|| behind(&row.table, name))
    })
}

/// A plug-in for the root of a library that the step is not handed, which does not say so: [`Plugin::at_hand`] is as the trait has it.
struct Silent(&'static str);

impl Plugin for Silent {
    fn root(&self) -> &str {
        self.0
    }
    fn describe(&self) -> String {
        format!("nothing under {}", self.0)
    }
    fn module(&self, name: &str) -> Result<PluginModule, String> {
        Err(format!("no module {name}"))
    }
    fn build<'t>(
        &self,
        at: &Bracket<'_>,
        _: &mut Scope<'_, '_, 't>,
    ) -> Result<crate::build::Node, Refusal> {
        Err(Refusal::new(at.whole, "no syntax"))
    }
    fn format(&self, at: &Bracket<'_>, _: &mut FmtScope<'_>) -> Result<String, Refusal> {
        Err(Refusal::new(at.whole, "no syntax"))
    }
}

/// How the text of a module begins that its plug-in fills with groups.
const FILLED: &str = "filled: ";

/// What such a text says, `filled: x : M.T = K.b`: one definition `x` (abstract, if it is called `shut`; if `walks`, the plug-in takes its imports' whole tables; if `picks`, its body is `K.late` where that was admitted), its type the item `T` of the module `M`, its body the item
/// `b` of `K`. The module's stated imports are `M` and `K`. With ` by P.Q` at the end, `K` is not stated, and the leaf `P.Q` is, which leads there.
/// With ` or P` at the end, `P` is stated too, and the body is `P.late` where `P` has that: a definition called `asks` asks for the name, one called `behind` seeks it in the modules
/// that `P`'s rows denote, and any other goes through `P`'s table. With ` uses P`, the module has the line `use P`, and `behind_its_own` seeks `late` behind its own rows.
/// With a bracket at the very end, the body is that use of the module's own syntax. A definition called `drops` has `K.b` for its body if antt refuses the use, and one called `applies` if it refuses `o` of `Aa.Own` at level 0. A module whose definition is called `stops` is refused once the plug-in has turned. One called `doubts` panics if it is admitted.
struct Filled<'s> {
    name: &'s str,
    ty: (&'s str, &'s str),
    body: (&'s str, &'s str),
    imports: Vec<&'s str>,
    leaf: Option<&'s str>,
    or: Option<&'s str>,
    uses: Option<&'s str>,
}

impl<'s> Filled<'s> {
    fn read(text: &'s str) -> Option<Filled<'s>> {
        let text = text.strip_prefix(FILLED)?;
        let text = text.split_once(" ⟦").map_or(text, |it| it.0);
        let (text, uses) = text
            .split_once(" uses ")
            .map_or((text, None), |(t, u)| (t, Some(u)));
        let (text, or) = text
            .split_once(" or ")
            .map_or((text, None), |(t, o)| (t, Some(o)));
        let (text, leaf) = text
            .split_once(" by ")
            .map_or((text, None), |(t, l)| (t, Some(l)));
        let words: Vec<&str> = text.split(' ').collect();
        let [name, ":", ty, "=", body] = words[..] else {
            panic!("a filled module's text: {text}")
        };
        let item = |path: &'s str| path.rsplit_once('.').expect("a module and a name");
        let (ty, body) = (item(ty), item(body));
        let mut imports = vec![ty.0, body.0];
        imports.dedup();
        imports.truncate(if leaf.is_some() { 1 } else { 2 });
        imports.extend(or);
        Some(Filled {
            leaf,
            or,
            uses,
            name,
            ty,
            body,
            imports,
        })
    }
}

mod by_need;
mod linked;
mod record;
mod shown;
mod ties;

/// A folder for one test's directories, removed at the end.
struct Room(PathBuf);

impl Room {
    fn new(tag: &str) -> Room {
        static MADE: std::sync::atomic::AtomicU32 = std::sync::atomic::AtomicU32::new(0);
        let root = std::env::temp_dir().join(format!(
            "antt-carried-{tag}{}-{}-{}",
            archive::tag(),
            std::process::id(),
            MADE.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
        ));
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(&root).expect("a folder");
        Room(root)
    }
}

impl Drop for Room {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

const AA_NAT: &str = "pub data N : Type 0 where\n  z : N\n  s : N → N\n\nabbrev pub one : N\none = s z\n\nabbrev pub unread : N\nunread = z\n";
const AA_MORE: &str = "from Aa.Nat use N, s, one\n\nabbrev pub two : N\ntwo = s one\n\nabbrev pub idle : N\nidle = one\n";
const BB: &str = "from Aa.Nat use N\nfrom Aa.More use two\n\nabbrev pub three : N\nthree = two\n";
const CC: &str = "from Bb.Top use three\n\nabbrev pub Path : (A : Type 0) → A → A → Type 0\nPath A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\nabbrev pub same : Path _ three three\nsame = λ i. three\n";

/// A module under no plug-in's root, which every step is handed as a text.
const LIB: &str = "pub data U : Type 0 where\n  u : U\n\nabbrev pub v : U\nv = u\n";

thread_local! {
    /// The text of that module in the steps that this test's thread runs from now on.
    static LIB_NOW: std::cell::RefCell<String> = std::cell::RefCell::new(LIB.to_string());
}

thread_local! {
    /// Whether the plug-ins of the steps that this test's thread runs from now on state a module named `Secret` as a child.
    static SECRET_STATED: std::cell::Cell<bool> = const { std::cell::Cell::new(true) };
    /// Whether, in those steps, the plug-in of a library that is not handed says that it is not at hand, or is [`Silent`].
    static SAYS_SO: std::cell::Cell<bool> = const { std::cell::Cell::new(true) };
    /// The native extensions that they enable.
    static NATIVES: std::cell::Cell<Option<antt_terms::native::NativeSet>> = const { std::cell::Cell::new(None) };
    /// Whether their caller wants the session afterward.
    static SESSION_WANTED: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// whether [`step_under`] carries nothing and wants no session, as an author's check does
    static AT_THE_TOP: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// How many bytes of stack the threads of those steps have, if not antt's usual large stack.
    static STACK_NOW: std::cell::Cell<Option<usize>> = const { std::cell::Cell::new(None) };
    /// How many steps a task of those steps may take, if not the usual.
    static STEPS_NOW: std::cell::Cell<Option<u64>> = const { std::cell::Cell::new(None) };
    /// How many GiB a task's values may take in those steps.
    static GIB_NOW: std::cell::Cell<u64> = const { std::cell::Cell::new(8) };
    /// The lower module that those steps are told to show, if any.
    static SHOWS: std::cell::Cell<Option<&'static str>> = const { std::cell::Cell::new(None) };
    /// The one that they are told to show if it has a file.
    static SHOWS_IF_FILED: std::cell::Cell<Option<&'static str>> = const { std::cell::Cell::new(None) };
    /// Where libraries are mounted in the projects of [`step_under`]: for which, which, at what path.
    static MOUNTS: std::cell::Cell<&'static [[&'static str; 3]]> = const { std::cell::Cell::new(&[]) };
    /// Whether those steps call no module their own.
    static STATEMENTS_ALONE: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// A file of the step's own directory that goes as soon as it is written.
    static GOES: std::cell::Cell<Option<&'static str>> = const { std::cell::Cell::new(None) };
    /// What happens in the next of those steps: when its library `Cc` is first asked for a module, and when the turn of `Cc.Top` is over.
    static MEANWHILE: std::cell::Cell<Option<[Meanwhile; 2]>> = const { std::cell::Cell::new(None) };
    static STANDS_BELOW: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    static TURNS: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// The libraries that those steps are handed as texts under no plug-in's root.
    static AS_TEXTS: std::cell::Cell<&'static [&'static str]> = const { std::cell::Cell::new(&[]) };
    /// The library that those steps take to be handed to every step.
    static EVERYWHERE: std::cell::Cell<&'static str> = const { std::cell::Cell::new("Core") };
    /// Of which modules those steps read and make record packs.
    static PACKS: std::cell::Cell<fn(&str, bool) -> bool> = const { std::cell::Cell::new(|_, _| true) };
    /// Which modules get files in those steps.
    static KEEPS_FILES: std::cell::Cell<fn(&str) -> bool> = const { std::cell::Cell::new(|_| true) };
    /// Whether those steps hand back what they carry.
    static HANDS_BACK: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    static INTERFACE: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    static TAKEN: std::cell::RefCell<crate::interface::Taken> = Default::default();
    /// Whether those steps allow holes.
    static HOLES: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// The module that a bug of antt's stops in those steps, if one does ([`crate::session::HEADER_TAKEN_FOR_ANOTHER`]).
    static A_BUG_STOPS: std::cell::Cell<Option<&'static str>> = const { std::cell::Cell::new(None) };
    /// Whether the texts of those steps keep their imports.
    static KEEPS: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// How many threads those steps draw.
    static JOBS: std::cell::Cell<usize> = const { std::cell::Cell::new(4) };
    /// The seed by which those steps draw them, if they are to have any.
    static DRAWS: std::cell::Cell<Option<u64>> = const { std::cell::Cell::new(None) };
    /// The module whose part those steps cannot open, and how many times.
    static FLAKY: std::cell::Cell<Option<(&'static str, usize)>> = const { std::cell::Cell::new(None) };
    /// the tables that those steps are given
    static PASSES: std::cell::RefCell<Vec<crate::passes::Table>> = const { std::cell::RefCell::new(Vec::new()) };
}

/// A host's run, with what the step is handed.
type AHostsRun = fn(&mut crate::session::Resolve<'_>, CheckOptions);

thread_local! {
    static AN_ENTRY: std::cell::Cell<Option<AHostsRun>> = const { std::cell::Cell::new(None) };
    static ENCODER: std::cell::Cell<crate::artifact::ItemEncoder> = Default::default();
}

/// For the text of a module that its plug-in has and does not build, and for which the resolver behind it has no text.
const WANTING: &str = "-- wanting";

/// For a name that its plug-in gives as a child, and has no module for.
const A_CHILD_ALONE: &str = "-- a child alone";

/// Another, which imports a module under a plug-in's root.
const OVER: &str = "from Aa.Base use B, b\n\nabbrev pub c : B\nc = b\n";

fn aa(nat: &str) -> Vec<(&'static str, String)> {
    vec![
        ("Aa.Nat", nat.to_string()),
        ("Aa.More", AA_MORE.to_string()),
    ]
}

/// One step of the build: the modules under `own` are checked over the cache directory `room/own`, with the libraries
/// `handed` (a root, its texts) and the directories of the steps `below`.
fn step(
    room: &Room,
    own: &'static str,
    roots: &[&str],
    handed: Vec<(&'static str, Vec<(&'static str, String)>)>,
    below: &[&str],
) -> LibraryChecked {
    step_as(room, own, roots, handed, below, true)
}

/// [`step`]. `carries`: it writes parts for the steps above it.
fn step_as(
    room: &Room,
    own: &'static str,
    roots: &[&str],
    handed: Vec<(&'static str, Vec<(&'static str, String)>)>,
    below: &[&str],
    carries: bool,
) -> LibraryChecked {
    step_if_it_opens(room, (own, roots), handed, below, carries).expect("the session opens")
}

fn step_if_it_opens(
    room: &Room,
    (own, roots): (&'static str, &[&str]),
    handed: Vec<(&'static str, Vec<(&'static str, String)>)>,
    below: &[&str],
    carries: bool,
) -> Result<LibraryChecked, String> {
    let dir = room.0.join(own);
    let below: Vec<Below> = (below.iter())
        // (`Folder=Root`: a folder under another name than the root's)
        .map(|b| b.split_once('=').unwrap_or((b, b)))
        .map(|(at, of)| Below {
            dir: room.0.join(at),
            modules: Default::default(),
            under: vec![format!("{of}.")],
            archive: None,
        })
        .map(archive::as_this_test_has_it)
        .map(|b| match FLAKY.get() {
            Some(fails) => record::flaky(b, fails),
            None => b,
        })
        .collect();
    let roots: Vec<String> = roots.iter().map(|r| r.to_string()).collect();
    let lib = LIB_NOW.with(|text| text.borrow().clone());
    let secret_stated = SECRET_STATED.with(std::cell::Cell::get);
    let says_so = SAYS_SO.with(std::cell::Cell::get);
    let (steps, session_wanted) = (STEPS_NOW.get(), SESSION_WANTED.get());
    let bytes = GIB_NOW.get() << 30;
    let (natives, stands_below) = (NATIVES.get().unwrap_or_default(), STANDS_BELOW.get());
    let (everywhere, keeps_records) = (EVERYWHERE.get(), PACKS.get());
    let (a_bug_stops, shows, allow_holes) = (A_BUG_STOPS.get(), SHOWS.get(), HOLES.get());
    let (if_filed, keeps_files) = (SHOWS_IF_FILED.get(), KEEPS_FILES.get());
    let (statements_alone, hands_back) = (STATEMENTS_ALONE.get(), HANDS_BACK.get());
    let (interface, interfaces) = (INTERFACE.get(), TAKEN.with_borrow(Clone::clone));
    let goes = GOES.get().map(|file| dir.join(file));
    let (meanwhile, at) = (MEANWHILE.take(), room.0.clone());
    let (as_texts, turns) = (AS_TEXTS.get(), TURNS.get());
    let (keeps, draws, jobs) = (KEEPS.get(), DRAWS.get(), JOBS.get());
    let (item_encoder, an_entry) = (ENCODER.get(), AN_ENTRY.get());
    let passes = PASSES.with_borrow(Clone::clone);
    let the_step = move |stack| {
        crate::session::HEADER_TAKEN_FOR_ANOTHER.set(a_bug_stops.map(str::to_string));
        let texts = [("Lib", &*lib), ("Over", OVER)].map(|(n, s)| (n.to_string(), s.to_string()));
        let mut texts = Map::from_iter(texts);
        let of_the_plugins = handed.iter().flat_map(|(_, modules)| modules);
        let held = of_the_plugins.filter(|(_, text)| text != WANTING);
        texts.extend(held.map(|(name, text)| (name.to_string(), text.clone())));
        let plugins = (handed.into_iter())
            .filter(|(root, _)| !as_texts.contains(root))
            .map(|(root, modules)| match modules.is_empty() && !says_so {
                true => Arc::new(Silent(root)) as Arc<dyn Plugin>,
                false => Arc::new(Texts {
                    root,
                    modules,
                    secret_stated,
                    stands_below,
                    turns,
                    keeps,
                    meanwhile: (meanwhile.filter(|_| root == "Cc"))
                        .map(|it| (it[0], at.clone()))
                        .into(),
                }) as Arc<dyn Plugin>,
            })
            .collect();
        let plugins = Plugins::new(plugins).expect("roots apart");
        let mut resolve = WithPlugins::new(Box::new(MemoryModules(texts)), plugins)
            .expect("each root is a library");
        let at_the_end = meanwhile.map(|it| {
            use crate::session::{Event::Done, Progress};
            Progress::to(move |event| {
                if matches!(
                    event,
                    Done {
                        module: "Cc.Top",
                        ..
                    }
                ) {
                    happens(it[1], at.clone());
                }
            })
        });
        let opts = CheckOptions {
            cache: Some(Cache { dir, threads: 0 }),
            cache_below: below,
            carry: carries.then(|| Own {
                modules: Default::default(),
                under: Vec::from_iter((!statements_alone).then(|| format!("{own}."))),
                shows: shows.iter().map(|it| it.to_string()).collect(),
                shows_if_filed: if_filed.iter().map(|it| it.to_string()).collect(),
                interface,
                everywhere: [everywhere.to_string()].into(),
                hands_back,
            }),
            progress: goes
                .map(|file| crate::session::Progress::to(move |_| _ = std::fs::remove_file(&file)))
                .or(at_the_end),
            session_wanted,
            keeps_records,
            keeps_files,
            natives,
            allow_holes,
            interfaces,
            item_encoder,
            passes,
            places: draws.map(|seed| Arc::new(crate::session::Drawn(jobs, seed)) as _),
            limits: match steps {
                Some(steps) => CheckOptions::on(stack).limits.with_max_steps(steps),
                None => CheckOptions::on(stack).limits,
            }
            .with_max_bytes(bytes),
            ..CheckOptions::on(stack)
        };
        an_entry.inspect(|run| run(&mut resolve, opts.clone()));
        check_modules(&roots, &mut resolve, opts).map_err(|why| why.to_string())
    };
    match STACK_NOW.with(std::cell::Cell::get) {
        None => antt_terms::with_large_stack(the_step),
        Some(bytes) => {
            let small = move || the_step(antt_terms::StackBudget::at_thread_entry(bytes));
            let thread = std::thread::Builder::new().stack_size(bytes);
            thread.spawn(small).expect("spawns").join().expect("ends")
        }
    }
}

/// What is wrong with a check, in short: each module that is not accepted, why it stopped, and its declarations' errors.
fn brief(c: &LibraryChecked) -> String {
    (c.modules.iter().filter(|m| !m.accepted()))
        .map(|m| {
            let errors: Vec<String> = (m.decls.iter())
                .flat_map(|d| {
                    d.errors
                        .iter()
                        .map(|e| format!("{}: {}", d.name, e.message.finding()))
                })
                .collect();
            let unadmitted: Vec<String> = (m.decls.iter())
                .filter(|d| d.status != crate::session::Status::Admitted)
                .map(|d| {
                    format!(
                        "{}: {:?}, goals {:?}, notes {:?}",
                        d.name, d.status, d.goals, d.notes
                    )
                })
                .collect();
            let errors = [errors, unadmitted].concat();
            let stopped = m.stopped.as_ref().map(|e| e.message.finding());
            format!(
                "{} ({:?}): stopped {stopped:?}; {errors:?}\n",
                m.name, m.checked_file
            )
        })
        .collect()
}

/// The files under `dir`, each by its place there, with its bytes.
pub(super) fn files(dir: &Path) -> Vec<(PathBuf, Vec<u8>)> {
    let mut out = Vec::new();
    let mut folders = vec![dir.to_path_buf()];
    while let Some(folder) = folders.pop() {
        for entry in std::fs::read_dir(&folder).into_iter().flatten().flatten() {
            match entry.path() {
                path if path.is_dir() => folders.push(path),
                path => out.push((
                    path.strip_prefix(dir).expect("under it").to_path_buf(),
                    std::fs::read(&path).expect("read"),
                )),
            }
        }
    }
    out.sort();
    out
}

/// The steps for `Aa` and `Bb`, over this text of `Aa.Nat`.
fn lower_steps(room: &Room, nat: &str) -> LibraryChecked {
    let a = step(
        room,
        "Aa",
        &["Aa.Nat", "Aa.More"],
        vec![("Aa", aa(nat))],
        &[],
    );
    assert!(a.accepted(), "{}", brief(&a));
    assert_eq!(a.carried, Some(Ok(Vec::new())), "nothing lies below Aa");
    let b = step(
        room,
        "Bb",
        &["Bb.Top"],
        vec![("Aa", aa(nat)), ("Bb", vec![("Bb.Top", BB.to_string())])],
        &["Aa"],
    );
    assert!(b.accepted(), "{}", brief(&b));
    b
}

/// A step that hands back what it carries gives the bytes that it would have written, and leaves no folder of parts, not an earlier run's either.
#[test]
fn what_is_handed_back_is_what_would_have_been_written() {
    let room = Room::new("handed-back");
    let written = lower_steps(&room, AA_NAT);
    assert_eq!(written.handed_back, Default::default());
    let dir = room.0.join("Bb");
    let before = files(&dir);
    HANDS_BACK.set(true);
    let handed = vec![("Aa", aa(AA_NAT)), ("Bb", vec![("Bb.Top", BB.to_string())])];
    let again = step(&room, "Bb", &["Bb.Top"], handed, &["Aa"]);
    HANDS_BACK.set(false);
    assert_eq!(again.carried, written.carried);
    let (mut all, back) = (files(&dir), &again.handed_back);
    assert!(all.iter().all(|(at, _)| !at.starts_with("carried")));
    let at = |file: FileBelow<'_>| file.place_in(Path::new(""));
    all.extend((back.parts.iter()).map(|(name, it)| (at(FileBelow::Part(name)), it.clone())));
    all.extend((back.rests.iter()).map(|(name, it)| (at(FileBelow::Rests(name)), it.clone())));
    all.sort();
    let but_the_sum = before.into_iter().filter(|it| it.0 != at(FileBelow::Sum));
    assert!(all == but_the_sum.collect::<Vec<_>>());
}

/// There are enough modules for five helpers to be started.
#[test]
fn what_is_carried_is_the_same_with_any_number_of_helpers() {
    use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
    static BY_HELPERS: AtomicUsize = AtomicUsize::new(0);
    let counted: crate::artifact::EncodeItems = |lists, g, items, sig| {
        // (the step's thread and the walks' have names)
        let helps = std::thread::current().name().is_none();
        BY_HELPERS.fetch_add(usize::from(helps), Relaxed);
        antt_text::binary::encode_with(lists, g, items, sig)
    };
    let names = Vec::from_iter((0..60).map(|k| &*format!("Aa.M{k}").leak()));
    let text = |k: usize| {
        let (line, below) = match k {
            0 => (String::new(), "z"),
            _ => (
                format!("pub from Aa.M{} use shut as below\n", k - 1),
                "below",
            ),
        };
        format!(
            "from Aa.Nat use N, z, s\n{line}\npub data T : Type 0 where\n  t : N → T\n\npub record R : Type 0 where\n  pub x : T\n\naxiom pub given : N\n\npub shut : N\nshut = s {below}\n\npub leans : N\nleans = given\n\nabbrev pub seen : R\nseen = record {{ x = t leans }}\n"
        )
    };
    let more = names.iter().enumerate().map(|(k, name)| (*name, text(k)));
    let aa = Vec::from_iter([("Aa.Nat", HEAD.to_string())].into_iter().chain(more));
    let uses = (0..60).map(|k| format!("from Aa.M{k} use R as R{k}, seen as o{k}\n"));
    let defs = (0..60).map(|k| format!("\nabbrev pub b{k} : R{k}\nb{k} = o{k}\n"));
    let bb = vec![("Bb.Top", uses.chain(defs).collect::<String>())];
    let carried = |jobs: usize| {
        let rooms = ["helpers", "helpers-shown", "helpers-texts"].map(Room::new);
        let of_aa = |room| step(room, "Aa", &names, vec![("Aa", aa.clone())], &[]);
        JOBS.set(jobs);
        DRAWS.set(Some(1));
        ENCODER.set(crate::artifact::ItemEncoder(counted));
        let a = of_aa(&rooms[0]);
        let handed = vec![("Aa", aa.clone()), ("Bb", bb.clone())];
        let b = step(&rooms[0], "Bb", &["Bb.Top"], handed, &["Aa"]);
        INTERFACE.set(true);
        STATEMENTS_ALONE.set(true);
        SHOWS.set(Some("Aa"));
        let shown = of_aa(&rooms[1]);
        AS_TEXTS.set(&["Aa"]);
        let texts = of_aa(&rooms[2]);
        AS_TEXTS.set(&[]);
        INTERFACE.set(false);
        STATEMENTS_ALONE.set(false);
        SHOWS.set(None);
        ENCODER.take();
        DRAWS.set(None);
        JOBS.set(4);
        [
            (0, "Aa", a),
            (0, "Bb", b),
            (1, "Aa", shown),
            (2, "Aa", texts),
        ]
        .map(|(at, own, step)| {
            // (no option accepts the axioms, so the steps are held to their declarations alone)
            use crate::session::Status::{Admitted, Axiom};
            let mut decls = step.modules.iter().flat_map(|m| &m.decls);
            let stands = decls.all(|d| matches!(d.status, Admitted | Axiom));
            let ran = step.modules.iter().all(|m| m.stopped.is_none());
            assert!(ran && stands, "{}", brief(&step));
            let all = files(&rooms[at].0.join(own).join("carried"));
            assert!(all.len() > 60, "{own}: {:?}", step.carried);
            all
        })
    };
    let alone = carried(1);
    assert!(carried(2) == alone && carried(6) == alone);
    assert!(BY_HELPERS.load(Relaxed) > 0 || antt_text::Pool::new(1).helpers() == 0);
}

/// With no record pack a step says and writes all else as with them: from nothing, over what a run of either kind left, and after an edit.
#[test]
fn a_step_with_no_record_packs_says_and_writes_all_else_as_ever() {
    let run = |room: &Room, packs: bool, more: &str| {
        PACKS.set(if packs { |_, _| true } else { |_, _| false });
        step(room, "Aa", &["Aa.More"], vec![("Aa", aa(AA_NAT))], &[]);
        let top = format!("{BB}\naxiom pub given : N\n\npub bad : N\nbad = N\n{more}");
        let handed = vec![("Aa", aa(AA_NAT)), ("Bb", vec![("Bb.Top", top)])];
        let b = step(room, "Bb", &["Bb.Top"], handed, &["Aa"]);
        PACKS.set(|_, _| true);
        let rows = b.modules.iter().flat_map(|m| &m.decls);
        let reused = rows.clone().filter(|d| d.reused).count();
        let words = |d: &crate::session::DeclReport| format!("{:?}", d.errors);
        let rows: Vec<_> = (rows.map(|d| (d.name.clone(), d.status, d.steps, words(d)))).collect();
        let (packs, rest): (Vec<_>, Vec<_>) =
            (files(&room.0).into_iter()).partition(|(at, _)| at.iter().any(|it| it == "records"));
        ((rows, b.carried, rest), packs, reused)
    };
    let edit = "\npub more : N\nmore = three\n";
    let (with, without) = (Room::new("packs"), Room::new("no-packs"));
    let (said, packs, _) = run(&with, true, "");
    let (said_without, none, _) = run(&without, false, "");
    assert!(said == said_without && !packs.is_empty() && none.is_empty());
    let (fresh, ..) = run(&Room::new("packs-fresh"), true, edit);
    // (packs that lie there are left alone; and a run that wants them and finds none elaborates every group)
    let (over_packs, left, reused) = run(&with, false, edit);
    assert!(over_packs == fresh && left == packs && reused == 0);
    let (over_none, made, reused) = run(&without, true, edit);
    assert!(over_none == fresh && !made.is_empty() && reused == 0);
    // (a pack that is older than the module's file still serves)
    let edit = "\npub other : N\nother = given\n";
    let (over_older, _, reused) = run(&with, true, edit);
    let (fresh, ..) = run(&Room::new("packs-fresh-again"), true, edit);
    assert!(over_older.2 == fresh.2 && reused > 0);
    // (the host says it module by module: here, of one of the two from its first edit on)
    let some = Room::new("some-packs");
    let made = ["", "\n-- edited\n"].map(|edit| {
        let mut texts = aa(AA_NAT);
        texts[1].1.push_str(edit);
        PACKS.set(|module, has_a_file| module == "Aa.Nat" || has_a_file);
        step(&some, "Aa", &["Aa.More"], vec![("Aa", texts)], &[]);
        PACKS.set(|_, _| true);
        files(&some.0.join("Aa/records")).len()
    });
    // (beside the built-in modules' file)
    assert_eq!(made, [2, 3]);
    // (nor does the check of one file make a pack)
    let dir = Room::new("no-packs-file").0.join("cache");
    let made = antt_terms::with_large_stack(move |stack| {
        let opts = CheckOptions {
            cache: Some(Cache {
                dir: dir.clone(),
                threads: 0,
            }),
            keeps_records: |_, _| false,
            ..CheckOptions::on(stack)
        };
        let mut none = MemoryModules(Map::new());
        let checked = crate::session::check_with(AA_NAT, "One", &mut none, opts);
        assert!(checked.accepted());
        let made = dir.join("records").exists();
        let _ = std::fs::remove_dir_all(dir.parent().expect("the room"));
        made
    });
    assert!(!made);
}

/// A module that gets no file is reported and carried as one that gets it, and leaves nothing else in the directory.
#[test]
fn a_module_that_gets_no_file_is_reported_and_carried_as_ever() {
    let top = format!(
        "{CC}\naxiom pub given : Path _ three three\n\npub leans : Path _ three three\nleans = given\n\npub bad : Path _ three three\nbad = three\n"
    );
    let made = [true, false].map(|keeps| {
        let room = Room::new("no-file");
        lower_steps(&room, AA_NAT);
        KEEPS_FILES.set(if keeps { |_| true } else { |it| it != "Cc.Top" });
        STATEMENTS_ALONE.set(true);
        SHOWS.set(Some("Cc.Top"));
        let bb = ("Bb", vec![("Bb.Top", BB.to_string())]);
        let handed = vec![
            ("Aa", Vec::new()),
            bb,
            ("Cc", vec![("Cc.Top", top.clone())]),
        ];
        let c = step(&room, "Cc", &["Cc.Top"], handed, &["Bb"]);
        SHOWS.set(None);
        STATEMENTS_ALONE.set(false);
        KEEPS_FILES.set(|_| true);
        let (parts, rest): (Vec<_>, Vec<_>) =
            (files(&room.0.join("Cc")).into_iter()).partition(|(at, _)| at.starts_with("carried"));
        assert_eq!(rest.is_empty(), !keeps);
        let rests_on = c.module("Cc.Top").expect("reported").rests_on.clone();
        (brief(&c), rests_on, c.carried, parts)
    });
    assert!(made[0] == made[1] && matches!(&made[0].2, Some(Ok(all)) if !all.is_empty()));
}

/// Its groups have no reads on record, so a later run must find no records of them.
#[test]
fn a_module_that_gets_no_file_leaves_no_record() {
    let room = Room::new("no-file-records");
    let top = "from Lib use N, z, k, Path\n\npub law : Path N k z\nlaw = λ _. z\n";
    let accepted = [("z", false), ("s z", true)].map(|(k, keeps)| {
        LIB_NOW.set(format!("{HEAD}abbrev pub k : N\nk = {k}\n"));
        KEEPS_FILES.set(if keeps { |_| true } else { |_| false });
        let handed = vec![("Cc", vec![("Cc.Top", top.to_string())])];
        step_as(&room, "Cc", &["Cc.Top"], handed, &[], false).accepted()
    });
    LIB_NOW.set(LIB.to_string());
    assert_eq!(accepted, [true, false]);
}

/// Nor does it vouch for what a reader did not find in it.
#[test]
fn a_module_that_gets_no_file_holds_no_read() {
    let room = Room::new("no-file-reads");
    let accepted = ["", "module {ℓ}\n"].map(|line| {
        let (dir, a) = (room.0.clone(), format!("{line}pub data M : Type 0 where\n"));
        antt_terms::with_large_stack(move |stack| {
            let opts = CheckOptions {
                cache: Some(Cache { dir, threads: 0 }),
                session_wanted: false,
                keeps_files: |it| it != "A",
                ..CheckOptions::on(stack)
            };
            let c = "use A .. as K\npub from B .. use N\n";
            let texts = [("A", &*a), ("B", "pub data N : Type 0 where\n"), ("C", c)];
            let texts = texts.map(|(name, text)| (name.to_string(), text.to_string()));
            let checked = check_modules(
                &["C".into()],
                &mut MemoryModules(Map::from_iter(texts)),
                opts,
            );
            checked.expect("it opens").accepted()
        })
    });
    assert_eq!(accepted, [true, false]);
}

/// A host that keeps records of no module begins no record of what was judged, and keeps up one that is there.
#[test]
fn with_no_records_no_record_of_what_was_judged_is_begun() {
    let room = Room::new("no-judged");
    let check = |keeps_records: fn(&str, bool) -> bool, edit: &str| {
        let (dir, text) = (room.0.clone(), format!("{AA_NAT}{edit}"));
        antt_terms::with_large_stack(move |stack| {
            let opts = CheckOptions {
                cache: Some(Cache { dir, threads: 0 }),
                session_wanted: false,
                keeps_records,
                ..CheckOptions::on(stack)
            };
            let mut texts = MemoryModules(Map::from_iter([("One".to_string(), text)]));
            check_modules(&["One".to_string()], &mut texts, opts).expect("it opens");
        });
        std::fs::read(room.0.join(crate::judged::FILE)).ok()
    };
    assert_eq!(check(|_, _| false, ""), None);
    let begun = check(|_, has_a_file| has_a_file, "");
    let kept_up = check(|_, _| false, "\n-- edited\n");
    assert!(begun.is_some() && kept_up.is_some() && begun != kept_up);
}

/// `Cc` is checked with no text and no checked file of `Aa`: what `Bb`'s items mention of it comes from the parts that
/// `Bb`'s step wrote. What they do not mention is not there.
#[test]
fn a_step_is_handed_the_step_below_and_nothing_beneath_that() {
    let room = Room::new("three");
    let b = lower_steps(&room, AA_NAT);
    assert_eq!(
        b.carried,
        Some(Ok(vec!["Aa.More".to_string(), "Aa.Nat".to_string()]))
    );
    // (what `antt print` lists of a part: its clusters by their keys, each after what it needs)
    let part =
        std::fs::read(room.0.join("Bb").join("carried").join("Aa.Nat.oantt")).expect("a part");
    let header = crate::artifact::Header::parse(&part).expect("a header");
    let listed = crate::carried::listed(&header, &part).expect("clusters");
    let keys: Vec<&str> = listed.iter().map(|(key, _)| &**key).collect();
    assert_eq!(keys, ["Aa.Nat.N", "Aa.Nat.one"]);
    let c = step(
        &room,
        "Cc",
        &["Cc.Top"],
        vec![
            ("Aa", Vec::new()),
            ("Bb", vec![("Bb.Top", BB.to_string())]),
            ("Cc", vec![("Cc.Top", CC.to_string())]),
        ],
        &["Bb"],
    );
    assert!(c.accepted(), "{}", brief(&c));
    // (a host that does not say that `Aa` is not at hand gets no parts)
    SAYS_SO.with(|says| says.set(false));
    let silent = step(
        &room,
        "Cs",
        &["Cs.Top"],
        vec![
            ("Aa", Vec::new()),
            ("Bb", vec![("Bb.Top", BB.to_string())]),
            ("Cs", vec![("Cs.Top", CC.to_string())]),
        ],
        &["Bb"],
    );
    SAYS_SO.with(|says| says.set(true));
    assert!(!silent.accepted(), "a part stood where nobody said so");
    assert!(
        brief(&silent).contains("no module Aa"),
        "{}",
        brief(&silent)
    );
    for m in ["Aa.Nat", "Aa.More", "Bb.Top"] {
        let origin = &c.module(m).expect("reported").origin;
        assert!(
            matches!(origin, ModuleOrigin::Artifact { .. }),
            "{m}: {origin:?}"
        );
    }
    let holds = |name: &str| c.globals.lookup(name).is_some();
    assert!(holds("Bb.Top.three") && holds("Aa.More.two") && holds("Aa.Nat.one"));
    assert!(c.globals.lookup_data("Aa.Nat.N").is_some());
    assert!(!holds("Aa.Nat.unread") && !holds("Aa.More.idle"));
    // what a part brought is told as an item of the module that the part is of; what this step checked is not told
    let told = super::on_trust::by_module(&c.globals, &c.table);
    for (module, name) in [
        ("Aa.Nat", "N"),
        ("Aa.Nat", "one"),
        ("Aa.More", "two"),
        ("Bb.Top", "three"),
    ] {
        let item = (module.to_string(), name.to_string());
        assert!(told.contains(&item), "{item:?} is not among {told:?}");
    }
    assert!(told.iter().all(|(m, _)| m != "Cc.Top"), "{told:?}");
    // what Cc's own items mention of Aa goes on, for a step above it
    assert_eq!(
        c.carried,
        Some(Ok(vec![
            "Aa.More".to_string(),
            "Aa.Nat".to_string(),
            "Bb.Top".to_string()
        ]))
    );
}

/// A caller that wants the session finds its roots in it, also one that comes as a part or from a lower step's file.
#[test]
fn over_parts_a_session_that_is_wanted_holds_its_roots() {
    let room = Room::new("wanted");
    lower_steps(&room, AA_NAT);
    for (root, item) in [("Bb.Top", "Bb.Top.three"), ("Aa.More", "Aa.More.two")] {
        for wanted in [false, true] {
            SESSION_WANTED.set(wanted);
            let handed = vec![("Aa", Vec::new()), ("Bb", vec![("Bb.Top", BB.to_string())])];
            let c = step_as(&room, "Cc", &[root], handed, &["Bb"], false);
            SESSION_WANTED.set(false);
            assert!(c.accepted(), "{}", brief(&c));
            assert_eq!(c.globals.lookup(item).is_some(), wanted, "{root}");
        }
    }
}

/// A dotted name goes down to a module that comes as a part. That `Aa` has the child `Nat` is known by the parts alone: the step has no text of `Aa`, and its plug-in states no children.
/// A part has no names for a text, so the name is refused, and is told so of `Aa.Nat`. So alone, and beside a line that has the part at hand; from nothing, and a second time over the
/// step's own directory.
#[test]
fn a_dotted_name_goes_down_to_a_module_that_comes_as_a_part() {
    let room = Room::new("a-path-into-a-part");
    lower_steps(&room, AA_NAT);
    for (own, top, header) in [
        ("Ca", "Ca.Top", ""),
        ("Cb", "Cb.Top", "from Bb.Top use three\n\n"),
    ] {
        let text = format!("{header}abbrev pub w : Aa.Nat.N\nw = Aa.Nat.one\n");
        for again in [false, true] {
            let c = step(
                &room,
                own,
                &[top],
                vec![
                    ("Aa", Vec::new()),
                    ("Bb", vec![("Bb.Top", BB.to_string())]),
                    (own, vec![(top, text.clone())]),
                ],
                &["Bb"],
            );
            let said = brief(&c);
            assert!(
                said.contains(
                    "w: `Aa.Nat.N`: module `Aa.Nat` has no `N` that can be named from here"
                ),
                "{text}again: {again}: {said}"
            );
        }
    }
}

/// So too through a row, and behind a qualifier for the row: `Bb.Top` passes `Aa.Nat` on as `NN`, and `Aa.Nat.Deep` comes as a part, which shows its names: the refusal is of the type.
#[test]
fn a_dotted_name_goes_down_behind_a_row_to_a_module_that_comes_as_a_part() {
    let room = Room::new("a-row-into-a-part");
    let aa = || {
        let deep = "from Aa.Nat use N, z\n\nabbrev pub dz : N\ndz = z\n";
        vec![
            ("Aa.Nat", AA_NAT.to_string()),
            ("Aa.Nat.Deep", deep.to_string()),
        ]
    };
    let a = step(
        &room,
        "Aa",
        &["Aa.Nat", "Aa.Nat.Deep"],
        vec![("Aa", aa())],
        &[],
    );
    assert!(a.accepted(), "{}", brief(&a));
    let bb = || {
        let text = "pub use Aa.Nat as NN\n\nabbrev pub k : Aa.Nat.N\nk = Aa.Nat.Deep.dz\n";
        vec![("Bb.Top", text.to_string())]
    };
    let handed = vec![("Aa", aa()), ("Bb", bb())];
    let b = step(&room, "Bb", &["Bb.Top"], handed, &["Aa"]);
    assert!(b.accepted(), "{}", brief(&b));
    for (own, top, header, path) in [
        ("Ca", "Ca.Top", "", "Bb.Top.NN.Deep.dz"),
        ("Cb", "Cb.Top", "use Bb.Top.NN as Q\n\n", "Q.Deep.dz"),
    ] {
        let text = format!("{header}abbrev pub w : Type 0\nw = {path}\n");
        for again in [false, true] {
            let handed = vec![
                ("Aa", Vec::new()),
                ("Bb", bb()),
                (own, vec![(top, text.clone())]),
            ];
            let said = brief(&step(&room, own, &[top], handed, &["Bb"]));
            assert!(
                said.contains("w: expected type `Type 0`, but this has type `"),
                "{text}again: {again}: {said}"
            );
        }
    }
}

/// A lower step's module went down behind a row of a library that this step is not handed, by a line, by a line that nothing uses, by a path, by a leaf that is stated for it, and through a row of its own library that passes such a row on. A part shows no rows, so the module's
/// file says where they led. It is taken.
#[test]
fn a_lower_steps_file_says_where_its_paths_led_behind_the_rows_of_a_part() {
    let room = Room::new("behind-a-parts-row");
    let aa = || {
        let deep = "from Aa.Nat use N, z\n\nabbrev pub dz : N\ndz = z\n";
        vec![
            ("Aa.Nat", AA_NAT.to_string()),
            ("Aa.Nat.Deep", deep.to_string()),
            ("Aa.M", "pub use Aa.Nat as NN\n".to_string()),
        ]
    };
    let all = ["Aa.Nat", "Aa.Nat.Deep", "Aa.M"];
    let a = step(&room, "Aa", &all, vec![("Aa", aa())], &[]);
    assert!(a.accepted(), "{}", brief(&a));
    let bb = || {
        let k =
            |header: &str, body: &str| format!("{header}\n\nabbrev pub k : Aa.Nat.N\nk = {body}\n");
        vec![
            ("Bb.Line", k("from Aa.M.NN.Deep use dz", "dz")),
            ("Bb.Idle", k("from Aa.M.NN.Deep use dz", "Aa.Nat.z")),
            ("Bb.Path", k("", "Aa.M.NN.Deep.dz")),
            ("Bb.Row", "pub use Aa.M.NN as N2\n".to_string()),
            ("Bb.Twice", k("from Bb.Row.N2.Deep use dz", "dz")),
            (
                "Bb.Leaf",
                "filled: k : Aa.Nat.N = Aa.Nat.Deep.dz by Aa.M.NN.Deep".to_string(),
            ),
        ]
    };
    let tops = ["Bb.Line", "Bb.Idle", "Bb.Path", "Bb.Leaf", "Bb.Twice"];
    let b = step(
        &room,
        "Bb",
        &tops,
        vec![("Aa", aa()), ("Bb", bb())],
        &["Aa"],
    );
    assert!(b.accepted(), "{}", brief(&b));
    let text =
        "from Bb.Line use k\nfrom Bb.Idle use k as l\nfrom Bb.Path use k as m\nfrom Bb.Leaf use k as n\nfrom Bb.Twice use k as o\n"
            .to_string();
    let cc = || ("Cc", vec![("Cc.Top", text.clone())]);
    let over_parts = vec![("Aa", Vec::new()), ("Bb", bb()), cc()];
    let c = step(&room, "Cc", &["Cc.Top"], over_parts, &["Bb"]);
    assert!(c.accepted(), "{}", brief(&c));
    for top in tops {
        let origin = &c.module(top).expect("reported").origin;
        assert!(origin.taken_from_its_file().is_some(), "{top}");
    }
}

/// Of a path behind a part's row, a step lists the module that the path leads to before the module that has the row. The lower step, which has the library whole, lists them the other
/// way round. So `Bb.Leaf`'s imports stand in another order in the step above, which opens it. There `Bb.Reader`, which took `Bb.Leaf`'s whole table, is held to the hash made of it.
#[test]
fn the_order_of_a_filled_modules_imports_is_no_change_of_its_table() {
    let room = Room::new("order-of-imports");
    let aa = || {
        let deep = "from Aa.Nat use N, z\n\nabbrev pub dz : N\ndz = z\n";
        vec![
            ("Aa.Nat", AA_NAT.to_string()),
            ("Aa.Nat.Deep", deep.to_string()),
            ("Aa.M", "pub use Aa.Nat as NN\n".to_string()),
        ]
    };
    let all = ["Aa.Nat", "Aa.Nat.Deep", "Aa.M"];
    let a = step(&room, "Aa", &all, vec![("Aa", aa())], &[]);
    assert!(a.accepted(), "{}", brief(&a));
    let bb = || {
        vec![
            (
                "Bb.Leaf",
                "filled: k : Aa.Nat.N = Aa.Nat.Deep.dz by Aa.M.NN.Deep".to_string(),
            ),
            (
                "Bb.Reader",
                "filled: walks : Aa.Nat.N = Bb.Leaf.k".to_string(),
            ),
            ("Bb.Api", "pub from Aa.Nat use N\n".to_string()),
        ]
    };
    let tops = ["Bb.Leaf", "Bb.Reader", "Bb.Api"];
    let b = step(
        &room,
        "Bb",
        &tops,
        vec![("Aa", aa()), ("Bb", bb())],
        &["Aa"],
    );
    assert!(b.accepted(), "{}", brief(&b));
    // (`Cc.First` has its turn first, and opens `Bb.Leaf`, before `Bb.Reader`'s file is judged)
    let first = "from Bb.Api use N\nfrom Bb.Leaf use k\n\nabbrev pub f : N\nf = k\n".to_string();
    let top = "from Bb.Api use N\nfrom Cc.First use f\nfrom Bb.Reader use walks\n\nabbrev pub t : N\nt = f\n\nabbrev pub u : N\nu = walks\n".to_string();
    let cc = ("Cc", vec![("Cc.First", first), ("Cc.Top", top)]);
    let c = step(
        &room,
        "Cc",
        &["Cc.Top"],
        vec![("Aa", Vec::new()), ("Bb", bb()), cc],
        &["Bb"],
    );
    assert!(c.accepted(), "{}", brief(&c));
    for lower in tops {
        let origin = &c.module(lower).expect("reported").origin;
        assert!(origin.taken_from_its_file().is_some(), "{lower}");
    }
}

/// A library that is at hand takes no part ([`Plugin::at_hand`]). So none stands in for a module that its plug-in has and does not
/// build, where only the text is wanting: that is the host's mistake, and is told.
#[test]
fn no_part_stands_in_for_a_module_whose_text_is_wanting() {
    let room = Room::new("wanting");
    lower_steps(&room, AA_NAT);
    let c = step(
        &room,
        "Cc",
        &["Cc.Top"],
        vec![
            ("Aa", vec![("Aa.Nat", WANTING.to_string())]),
            ("Bb", vec![("Bb.Top", BB.to_string())]),
            ("Cc", vec![("Cc.Top", CC.to_string())]),
        ],
        &["Bb"],
    );
    let said = brief(&c);
    assert!(!c.accepted());
    assert!(
        said.contains(
            "(texts under Aa) does not build it, and the host's resolver has no text for it"
        ),
        "{said}"
    );
}

/// Nor do the parts below such a module make a node of it, since its library is at hand ([`Plugin::at_hand`]). Its plug-in leaves its
/// children to its header, which nobody can read, so a path through it is refused for the wanting text.
#[test]
fn no_part_makes_a_node_of_a_module_whose_text_is_wanting() {
    const KID: &str = "pub data K : Type 0 where\n  k : K\n";
    const OVER_KID: &str = "from Aa.Unstated.Kid use K, k\n\nabbrev pub top : K\ntop = k\n";
    let room = Room::new("wanting-node");
    let aa = || {
        vec![
            ("Aa.Unstated", "pub mod Kid\n".to_string()),
            ("Aa.Unstated.Kid", KID.to_string()),
        ]
    };
    let bb = || vec![("Bb.Top", OVER_KID.to_string())];
    let a = step(&room, "Aa", &["Aa.Unstated.Kid"], vec![("Aa", aa())], &[]);
    assert!(a.accepted(), "{}", brief(&a));
    let b = step(
        &room,
        "Bb",
        &["Bb.Top"],
        vec![("Aa", aa()), ("Bb", bb())],
        &["Aa"],
    );
    assert!(b.accepted(), "{}", brief(&b));
    let part = (room.0.join("Bb").join("carried")).join("Aa.Unstated.Kid.oantt");
    assert!(part.exists(), "PREMISE: a part of the child lies below");
    let c = step(
        &room,
        "Cc",
        &["Cc.Top"],
        vec![
            ("Aa", vec![("Aa.Unstated", WANTING.to_string())]),
            ("Bb", bb()),
            ("Cc", vec![("Cc.Top", "use Aa.Unstated.Kid\n".to_string())]),
        ],
        &["Bb"],
    );
    let said = brief(&c);
    assert!(!c.accepted());
    assert!(
        said.contains(
            "(texts under Aa) does not build it, and the host's resolver has no text for it"
        ),
        "{said}"
    );
}

/// What the step for `Bb` writes keeps every byte after an edit in `Aa` to what `Bb` neither read nor carries, and moves
/// with the body of a definition that it carries.
#[test]
fn the_step_above_an_edit_writes_the_same_bytes_unless_it_carries_what_moved() {
    let written = |tag: &str, nat: &str| {
        let room = Room::new(tag);
        lower_steps(&room, nat);
        let all = files(&room.0.join("Bb"));
        // (the record packs are the step's own scratch: no later step is handed them, and they hold marks of the run)
        (all.into_iter())
            .filter(|(path, _)| !path.starts_with("records"))
            .collect::<Vec<_>>()
    };
    let first = written("bytes-0", AA_NAT);
    assert!(first.iter().any(|(path, _)| path.starts_with("carried")));
    let unread = AA_NAT.replace("unread = z", "unread = s z");
    let commented = format!("-- a comment\n{AA_NAT}\nabbrev pub new : N\nnew = z\n");
    for (tag, nat) in [("bytes-1", &unread), ("bytes-2", &commented)] {
        assert_ne!(nat, AA_NAT);
        let now = written(tag, nat);
        let names =
            |all: &[(PathBuf, Vec<u8>)]| all.iter().map(|f| f.0.clone()).collect::<Vec<_>>();
        assert_eq!(names(&now), names(&first), "{tag}");
        let moved: Vec<&PathBuf> = (now.iter().zip(&first))
            .filter(|(now, was)| now != was)
            .map(|(now, _)| &now.0)
            .collect();
        assert!(moved.is_empty(), "{tag}: {moved:?}");
    }
    let carried = AA_NAT.replace("one = s z", "one = s (s z)");
    assert_ne!(carried, AA_NAT);
    let part = |all: &[(PathBuf, Vec<u8>)]| {
        let nat = all
            .iter()
            .find(|f| f.0 == Path::new("carried/Aa.Nat.oantt"));
        nat.expect("a part of Aa.Nat").1.clone()
    };
    assert!(part(&written("bytes-3", &carried)) != part(&first));
}

/// Two libraries over `Aa`, each of which carries another part of `Aa.Nat`, and a fourth over both. The two parts are joined:
/// what either holds is there, and what both hold (a data type, a record, a definition that is abstract, as definitions are unless
/// marked) is there once. What `Cc` carries on has the same bytes in whichever order the two are listed, and where
/// `Aa` is at hand whole. `Bb` also imports a library of which it mentions nothing. And `Cc`'s directory holds nothing of a lower step's own
/// modules but parts.
#[test]
fn two_parts_of_one_module_are_joined() {
    SESSION_WANTED.set(true);
    let nat = format!(
        "{AA_NAT}\npub record Pair : Type 0 where\n  pub fst : N\n  pub snd : N\n\npub closed : Pair\nclosed = record {{ fst = z; snd = z }}\n\nabbrev pub spare : N\nspare = z\n"
    );
    let bb = "from Aa.Nat use N, one, Pair, closed\nuse Xx.Idle\n\nabbrev pub three : N\nthree = one\n\nabbrev pub left : Pair\nleft = closed\n";
    let bd = "from Aa.Nat use N, unread, Pair, closed\n\nabbrev pub four : N\nfour = unread\n\nabbrev pub right : Pair\nright = closed\n";
    let cc = "from Bb.Top use three, left\nfrom Bd.Top use four, right\n\nabbrev pub Path : (A : Type 0) → A → A → Type 0\nPath A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\nabbrev pub p : Path _ three three\np = λ i. three\n\nabbrev pub q : Path _ four four\nq = λ i. four\n\nabbrev pub same : Path _ left right\nsame = λ i. left\n";
    let xx = || {
        vec![(
            "Xx.Idle",
            "pub data U : Type 0 where\n  u : U\n".to_string(),
        )]
    };
    let top = |root: &'static str, text: &str| {
        (
            root,
            vec![(
                ["Bb.Top", "Bd.Top", "Cc.Top"][["Bb", "Bd", "Cc"]
                    .iter()
                    .position(|r| *r == root)
                    .expect("one of three")],
                text.to_string(),
            )],
        )
    };
    let carried_on = |tag: &str, whole: bool, below: &[&str]| {
        let room = Room::new(tag);
        let a = step(
            &room,
            "Aa",
            &["Aa.Nat", "Aa.More"],
            vec![("Aa", aa(&nat))],
            &[],
        );
        assert!(a.accepted(), "{}", brief(&a));
        let x = step(&room, "Xx", &["Xx.Idle"], vec![("Xx", xx())], &[]);
        assert!(x.accepted(), "{}", brief(&x));
        let b = step(
            &room,
            "Bb",
            &["Bb.Top"],
            vec![("Aa", aa(&nat)), ("Xx", xx()), top("Bb", bb)],
            &["Aa", "Xx"],
        );
        assert!(b.accepted(), "{}", brief(&b));
        let d = step(
            &room,
            "Bd",
            &["Bd.Top"],
            vec![("Aa", aa(&nat)), top("Bd", bd)],
            &["Aa"],
        );
        assert!(d.accepted(), "{}", brief(&d));
        assert_eq!(d.carried, Some(Ok(vec!["Aa.Nat".to_string()])));
        let of_aa = if whole { aa(&nat) } else { Vec::new() };
        let c = step(
            &room,
            "Cc",
            &["Cc.Top"],
            vec![
                ("Aa", of_aa),
                ("Xx", Vec::new()),
                top("Bb", bb),
                top("Bd", bd),
                top("Cc", cc),
            ],
            below,
        );
        assert!(c.accepted(), "{tag}: {}", brief(&c));
        let holds = |name: &str| c.globals.lookup(name).is_some();
        assert!(
            holds("Aa.Nat.one") && holds("Aa.Nat.unread") && holds("Aa.Nat.closed"),
            "{tag}"
        );
        assert_eq!(holds("Aa.Nat.spare"), whole, "{tag}");
        let all = files(&room.0.join("Cc"));
        let (parts, others): (Vec<_>, Vec<_>) = all
            .into_iter()
            .partition(|(path, _)| path.starts_with("carried"));
        let strays: Vec<&PathBuf> = (others.iter().map(|f| &f.0))
            .filter(|path| !path.starts_with("records") && *path != Path::new("Cc.Top.oantt"))
            .collect();
        assert!(strays.is_empty(), "{tag}: {strays:?}");
        parts
    };
    let first = carried_on("diamond-0", false, &["Bb", "Bd"]);
    assert!(
        first
            .iter()
            .any(|f| f.0 == Path::new("carried/Aa.Nat.oantt"))
    );
    assert!(carried_on("diamond-1", false, &["Bd", "Bb"]) == first);
    assert!(carried_on("diamond-2", true, &["Aa", "Bb", "Bd"]) == first);
}

/// A module of `Aa` that only passes on another's items, and one that `Bb` imports and never uses, each have a part all the same, an
/// empty one: `Bb`'s file is taken only where each of its imports has a file. The first leads to the part of the module whose
/// items it passes on: a later step's graph has nothing else to go by.
#[test]
fn a_part_leads_to_the_parts_of_what_its_module_reaches() {
    let room = Room::new("leads");
    let aa = || {
        vec![
            (
                "Aa.Deep",
                "pub data N : Type 0 where\n  z : N\n".to_string(),
            ),
            ("Aa.Mid", "pub from Aa.Deep use N, z\n".to_string()),
            (
                "Aa.Idle",
                "pub data I : Type 0 where\n  i : I\n".to_string(),
            ),
        ]
    };
    let bb = || {
        vec![(
            "Bb.Top",
            "pub from Aa.Mid use N, z\nuse Aa.Idle\n\nabbrev pub naught : N\nnaught = z\n"
                .to_string(),
        )]
    };
    let a = step(&room, "Aa", &["Aa.Mid", "Aa.Idle"], vec![("Aa", aa())], &[]);
    assert!(a.accepted(), "{}", brief(&a));
    let b = step(
        &room,
        "Bb",
        &["Bb.Top"],
        vec![("Aa", aa()), ("Bb", bb())],
        &["Aa"],
    );
    assert!(b.accepted(), "{}", brief(&b));
    let all = ["Aa.Deep", "Aa.Idle", "Aa.Mid"]
        .map(str::to_string)
        .to_vec();
    assert_eq!(b.carried, Some(Ok(all)));
    let cc = "from Bb.Top use N, naught\n\nabbrev pub again : N\nagain = naught\n";
    let c = step(
        &room,
        "Cc",
        &["Cc.Top"],
        vec![
            ("Aa", Vec::new()),
            ("Bb", bb()),
            ("Cc", vec![("Cc.Top", cc.to_string())]),
        ],
        &["Bb"],
    );
    assert!(c.accepted(), "{}", brief(&c));
    let origin = &c.module("Bb.Top").expect("reported").origin;
    assert!(
        matches!(origin, ModuleOrigin::Artifact { .. }),
        "{origin:?}"
    );
    assert!(
        c.globals.lookup_data("Aa.Deep.N").is_some()
            && c.globals.lookup_data("Aa.Idle.I").is_none()
    );
}

/// A module under no plug-in's root cannot come as a part, and every step is handed it. So no part of it is written, though
/// what is carried mentions it. The part that mentions it imports it: no text of `Bb` or `Cc` names it.
#[test]
fn a_module_under_no_plugins_root_is_not_carried() {
    let room = Room::new("text");
    let aa = || {
        vec![(
            "Aa.Uses",
            "pub from Lib use U\nfrom Lib use v\n\nabbrev pub w : U\nw = v\n".to_string(),
        )]
    };
    let bb = || {
        vec![(
            "Bb.Top",
            "pub from Aa.Uses use U\nfrom Aa.Uses use w\n\nabbrev pub x : U\nx = w\n".to_string(),
        )]
    };
    let a = step(&room, "Aa", &["Aa.Uses"], vec![("Aa", aa())], &[]);
    assert!(a.accepted(), "{}", brief(&a));
    let b = step(
        &room,
        "Bb",
        &["Bb.Top"],
        vec![("Aa", aa()), ("Bb", bb())],
        &["Aa"],
    );
    assert!(b.accepted(), "{}", brief(&b));
    assert_eq!(b.carried, Some(Ok(vec!["Aa.Uses".to_string()])));
    let cc = "from Bb.Top use U, x\n\nabbrev pub y : U\ny = x\n";
    let c = step(
        &room,
        "Cc",
        &["Cc.Top"],
        vec![
            ("Aa", Vec::new()),
            ("Bb", bb()),
            ("Cc", vec![("Cc.Top", cc.to_string())]),
        ],
        &["Bb"],
    );
    assert!(c.accepted(), "{}", brief(&c));
}

/// What a lower step wrote of a module cannot be used where an import of it was stopped, and the module's error says so in words. Its importers are told where it began all the same, and that
/// error once, as over a chain of texts. Here a bug of antt's stops `Lib`, which every step is handed as a text. Over it stand a part, `Aa.Uses`; a lower step's checked
/// file, `Bb.Top`; and a text, `Cc.Top`.
#[test]
fn what_a_lower_step_wrote_over_a_stopped_import_names_where_it_began() {
    let room = Room::new("began");
    let aa = || {
        vec![(
            "Aa.Uses",
            "pub from Lib use U\nfrom Lib use v\n\nabbrev pub w : U\nw = v\n".to_string(),
        )]
    };
    let bb = || {
        vec![(
            "Bb.Top",
            "pub from Aa.Uses use U\nfrom Aa.Uses use w\n\nabbrev pub x : U\nx = w\n".to_string(),
        )]
    };
    let a = step(&room, "Aa", &["Aa.Uses"], vec![("Aa", aa())], &[]);
    assert!(a.accepted(), "{}", brief(&a));
    let b = step(
        &room,
        "Bb",
        &["Bb.Top"],
        vec![("Aa", aa()), ("Bb", bb())],
        &["Aa"],
    );
    assert!(b.accepted(), "{}", brief(&b));
    let cc = "from Bb.Top use U, x\n\nabbrev pub y : U\ny = x\n";
    A_BUG_STOPS.set(Some("Lib"));
    let c = step(
        &room,
        "Cc",
        &["Cc.Top"],
        vec![
            ("Aa", Vec::new()),
            ("Bb", bb()),
            ("Cc", vec![("Cc.Top", cc.to_string())]),
        ],
        &["Bb"],
    );
    A_BUG_STOPS.set(None);
    let stopped = |name: &str| {
        let m = c
            .module(name)
            .unwrap_or_else(|| panic!("{name} is reported"));
        m.stopped
            .clone()
            .unwrap_or_else(|| panic!("{name} stopped"))
    };
    let lib = stopped("Lib");
    let began = format!(
        "could not be checked, because of a bug in antt ({})",
        lib.words()
    );
    assert_eq!(
        stopped("Aa.Uses").words(),
        format!(
            "module `Aa.Uses`: it is not at hand, and the part of it from a lower step of the build cannot be used: import Lib not loaded from an artifact (module Lib: {began})"
        )
    );
    assert_eq!(
        stopped("Bb.Top").words(),
        format!(
            "module `Bb.Top`: its checked file, which a lower step of the build wrote, cannot be used: import Aa.Uses not loaded from an artifact (module Aa.Uses: rests on module `Lib`, which {began})"
        )
    );
    // (As data. Each is told anew as antt's fault, since a bug in antt stopped the import: the finding holds the refusal, with its own matter. No step is to be run again: an import cannot be had.)
    for (name, held) in [
        (
            "Aa.Uses",
            r#"{"code":"part-from-a-lower-step-cannot-be-used","module":{"spelled":"Aa.Uses","whole":"Aa.Uses"},"run_it_again":false,"why":{"not_yet_data":"why-of-the-loader"}}"#,
        ),
        (
            "Bb.Top",
            r#"{"code":"checked-file-of-a-lower-step-cannot-be-used","module":{"spelled":"Bb.Top","whole":"Bb.Top"},"run_them_again":false,"why":{"not_yet_data":"why-of-the-loader"}}"#,
        ),
    ] {
        let told: serde_json::Value =
            serde_json::from_str(&super::matter_session::matter_of(&stopped(name))).expect("JSON");
        assert_eq!(
            told["code"], "imported-module-stopped-on-a-fault-of-antt",
            "{name}"
        );
        assert_eq!(
            told["refusal"]["matter"].to_string(),
            held,
            "{name}: {told}"
        );
    }
    let top = stopped("Cc.Top");
    assert_eq!(
        top.words(),
        format!("module `Bb.Top`: rests on module `Lib`, which {began}")
    );
    let [crate::message::Part::ImportRefused(refused)] = top.message.found() else {
        panic!("one part: {:?}", top.message)
    };
    let crate::message::WhyNot::Stopped { bottom, .. } = &refused.why else {
        panic!("a stopped import: {refused:?}")
    };
    assert_eq!((bottom.module(), bottom.error()), ("Lib", &lib));
    // Likewise where `Lib` has an error of its own. What the lower steps wrote says nothing of it in words, and hands it up all the same.
    LIB_NOW
        .with(|text| *text.borrow_mut() = format!("{LIB}\nabbrev pub broken : U\nbroken = ( (\n"));
    let c = step(
        &room,
        "Cd",
        &["Cd.Top"],
        vec![
            ("Aa", Vec::new()),
            ("Bb", bb()),
            ("Cd", vec![("Cd.Top", cc.to_string())]),
        ],
        &["Bb"],
    );
    LIB_NOW.with(|text| *text.borrow_mut() = LIB.to_string());
    let stopped = |name: &str| {
        let m = c
            .module(name)
            .unwrap_or_else(|| panic!("{name} is reported"));
        m.stopped
            .clone()
            .unwrap_or_else(|| panic!("{name} stopped"))
    };
    let lib = stopped("Lib");
    assert_eq!(lib.kind, crate::elab::error::ElabErrorKind::Parse);
    let top = stopped("Bb.Top");
    assert!(!top.words().contains("again"), "{}", top.words());
    assert_eq!(
        stopped("Cd.Top").words(),
        format!(
            "module `Bb.Top`: rests on module `Lib`, which has errors ({})",
            lib.words()
        )
    );
}

/// A part that cannot be used, because another build of antt wrote it or because its items do not load, stops the module
/// that it stands for, with the reason. Nothing is put in its place: the part is a lower step's.
#[test]
fn a_part_that_cannot_be_used_stops_its_module() {
    for (tag, before, put_in, why) in [
        (
            "other-build",
            &b"--@ kernel "[..],
            &b"another-"[..],
            "another build of antt wrote it",
        ),
        (
            "no-items",
            &antt_text::binary::MAGIC[..3],
            b"?",
            "cannot be used",
        ),
    ] {
        let room = Room::new(tag);
        lower_steps(&room, AA_NAT);
        let path = room.0.join("Bb").join("carried").join("Aa.Nat.oantt");
        let part = std::fs::read(&path).expect("a part");
        let at = (part.windows(before.len()).position(|w| w == before)).expect("it is there");
        let forged = match tag {
            "other-build" => [
                &part[..at + before.len()],
                put_in,
                &part[at + before.len()..],
            ]
            .concat(),
            // (a byte of the first cluster's items, in place: the lengths stay)
            _ => [&part[..at], put_in, &part[at + 1..]].concat(),
        };
        let forged = crate::artifact::resealed(&forged).expect("a body line");
        std::fs::write(&path, forged).expect("written");
        let c = step(
            &room,
            "Cc",
            &["Cc.Top"],
            vec![
                ("Aa", Vec::new()),
                ("Bb", vec![("Bb.Top", BB.to_string())]),
                ("Cc", vec![("Cc.Top", CC.to_string())]),
            ],
            &["Bb"],
        );
        assert!(!c.accepted(), "{tag}");
        assert!(brief(&c).contains(why), "{tag}: {}", brief(&c));
        assert!(!room.0.join("Cc").join("Aa.Nat.oantt").exists(), "{tag}");
    }
}

/// What a lower step wrote may meet one of this run's limits as it is taken in: here the stack's, on a thread with a small one, at an item
/// that nests deeply. That is no fault of any text, and antt could not tell: the module is stopped at the limit, and the verdict of
/// each module that is not accepted is the limit's, not the user's. By both roads:
/// - a part, at a cluster that is not its first: the data type's has come in by then;
/// - a lower step's checked file that reaches a part, which is not checked from its text in the file's place.
///
/// Nothing of the lower steps' is touched, and nobody is told to run them again, which would change nothing. A run with room accepts all.
#[test]
fn what_a_lower_step_wrote_meets_a_limit_and_no_text_is_blamed() {
    use crate::elab::error::{ElabErrorKind, Limit};
    use crate::session::Verdict;
    let nest = |inmost: &str| format!("{}{inmost}{}", "s (".repeat(20_000), ")".repeat(20_000));
    let deep_nat = AA_NAT.replace("one = s z", &format!("one = {}", nest("z")));
    let deep_bb = BB
        .replace("from Aa.Nat use N", "from Aa.Nat use N, s")
        .replace("three = two", &format!("three = {}", nest("two")));
    for (tag, nat, bb, stopped) in [
        ("a-part-at-a-limit", &*deep_nat, BB, "Aa.Nat"),
        ("a-file-over-parts-at-a-limit", AA_NAT, &*deep_bb, "Bb.Top"),
    ] {
        let room = Room::new(tag);
        let a = step(
            &room,
            "Aa",
            &["Aa.Nat", "Aa.More"],
            vec![("Aa", aa(nat))],
            &[],
        );
        assert!(a.accepted(), "{tag}: {}", brief(&a));
        let handed = vec![("Aa", aa(nat)), ("Bb", vec![("Bb.Top", bb.to_string())])];
        let b = step(&room, "Bb", &["Bb.Top"], handed, &["Aa"]);
        assert!(b.accepted(), "{tag}: {}", brief(&b));
        let below = || [files(&room.0.join("Aa")), files(&room.0.join("Bb"))];
        let before = below();
        let top = || {
            let handed = vec![
                ("Aa", Vec::new()),
                ("Bb", vec![("Bb.Top", bb.to_string())]),
                ("Cc", vec![("Cc.Top", CC.to_string())]),
            ];
            step(&room, "Cc", &["Cc.Top"], handed, &["Bb"])
        };
        // (The least stack that a budget takes, of which half is its margin: some 50 bytes for each level of the nest, where the
        // kernel's scope pass takes a few hundred. With 16 MiB the step goes through.)
        STACK_NOW.set(Some(2 << 20));
        let c = top();
        STACK_NOW.set(None);
        let at = (c.modules.iter().find(|m| m.name == stopped)).expect("reported");
        let stop = at.stopped.as_ref().expect("it is stopped");
        assert_eq!(
            (&stop.kind, stop.limit),
            (&ElabErrorKind::ResourceLimit, Some(Limit::Stack)),
            "{tag}: {}",
            brief(&c)
        );
        let words = stop.message.finding();
        assert!(
            words.contains("went over one of this run's limits"),
            "{tag}: {words}"
        );
        assert_eq!(
            super::matter_session::matter_of(stop),
            format!(
                r#"{{"code":"taking-in-the-work-of-a-lower-step-met-a-limit","limit":"stack","module":{{"spelled":"{stopped}","whole":"{stopped}"}},"why":{{"not_yet_data":"why-of-the-loader"}}}}"#
            ),
            "{tag}"
        );
        // (the loader's clause, which is no data yet, is what the sentence ends in)
        let Some(crate::matter::Matter::ResourceLimit(found)) = stop.message.matter() else {
            panic!("{tag}: {words}")
        };
        let crate::matter::resource_limit::Finding::TakingInTheWorkOfALowerStepMetALimit {
            why,
            ..
        } = &**found
        else {
            panic!("{tag}: {found:?}")
        };
        let [crate::message::Part::Unsorted(why)] = why.parts() else {
            panic!("{tag}: {why:?}")
        };
        assert_eq!(
            words,
            format!(
                "module `{stopped}`: taking in what a lower step of the build wrote of it went over one of this run's limits: {why}"
            ),
            "{tag}"
        );
        assert!(why.len() > 20, "{tag}: {why}");
        assert!(!brief(&c).contains(" again"), "{tag}: {}", brief(&c));
        let verdicts: Vec<_> = (c.modules.iter().filter(|m| !m.accepted()))
            .map(|m| (m.name.as_str(), m.verdict()))
            .collect();
        assert!(
            verdicts.iter().any(|(name, _)| *name == "Cc.Top"),
            "{tag}: {verdicts:?}"
        );
        assert!(
            verdicts.iter().all(|(_, v)| *v == Verdict::OutOfStack),
            "{tag}: {verdicts:?}"
        );
        assert!(
            before == below(),
            "{tag}: a lower step's directory has changed"
        );
        let c = top();
        assert!(c.accepted(), "{tag}: {}", brief(&c));
    }
}

/// A checked file states the limits that it was made under, and a run with lower ones passes it over: under those the check might not
/// have gone through. A module with a text is then checked from it. A part has none, and a lower step's file that reaches a part cannot be
/// checked again either. So antt cannot tell whether such a module passes under this run's limits, which is no finding against any
/// text: the module is stopped for want of the limit that falls short, and the verdict of each module that is not accepted is that
/// limit's. The stop gives both sets of figures and both ways round. Nothing of the lower steps' is touched. A run under the lower
/// steps' limits accepts all.
#[test]
fn a_check_under_lower_limits_than_a_lower_steps_cannot_tell() {
    use crate::elab::error::Limit;
    use crate::session::Verdict;
    let usual = antt_terms::store::Limits::DEFAULT_MAX_STEPS;
    let room = Room::new("lower-limits");
    STEPS_NOW.set(Some(2 * usual));
    lower_steps(&room, AA_NAT);
    let below = || [files(&room.0.join("Aa")), files(&room.0.join("Bb"))];
    let before = below();
    let top = || {
        let handed = vec![
            ("Aa", Vec::new()),
            ("Bb", vec![("Bb.Top", BB.to_string())]),
            ("Cc", vec![("Cc.Top", CC.to_string())]),
        ];
        step(&room, "Cc", &["Cc.Top"], handed, &["Bb"])
    };
    STEPS_NOW.set(None);
    let c = top();
    let part = (c.modules.iter().find(|m| m.name == "Aa.Nat")).expect("reported");
    let stop = part.stopped.as_ref().expect("it is stopped");
    assert_eq!(stop.limit, Some(Limit::Steps), "{}", brief(&c));
    let words = stop.message.finding();
    for said in [
        &*format!("{} steps", 2 * usual),
        &*format!("{usual} steps"),
        "Give this run those limits, or run the lower steps under this run's",
    ] {
        assert!(words.contains(said), "no {said:?} in {words}");
    }
    for advice in ["step again", "steps again"] {
        assert!(!brief(&c).contains(advice), "{}", brief(&c));
    }
    assert_eq!(
        super::matter_session::matter_of(stop),
        r#"{"code":"work-of-a-lower-step-made-under-higher-limits","limit":"steps","module":{"spelled":"Aa.Nat","whole":"Aa.Nat"},"why":{"not_yet_data":"why-of-the-loader"}}"#
    );
    assert!(stop.message.raising().eq([crate::message::RunLimit::Steps]));
    let verdicts: Vec<_> = (c.modules.iter().filter(|m| !m.accepted()))
        .map(|m| (m.name.as_str(), m.verdict()))
        .collect();
    assert!(
        verdicts.iter().any(|(name, _)| *name == "Cc.Top"),
        "{verdicts:?}"
    );
    assert!(
        verdicts.iter().all(|(_, v)| *v == Verdict::StepLimit),
        "{verdicts:?}"
    );
    assert!(before == below(), "a lower step's directory has changed");
    STEPS_NOW.set(Some(2 * usual));
    let c = top();
    STEPS_NOW.set(None);
    assert!(c.accepted(), "{}", brief(&c));
}

/// Two steps carry parts of `Aa.Nat`, one of them under another step limit. The check above stops at the step limit, whichever step it asks first.
#[test]
fn parts_serve_a_check_only_if_each_does() {
    let usual = antt_terms::store::Limits::DEFAULT_MAX_STEPS;
    let room = Room::new("parts-of-two-limits");
    STEPS_NOW.set(Some(2 * usual));
    lower_steps(&room, AA_NAT);
    STEPS_NOW.set(None);
    std::fs::rename(room.0.join("Bb"), room.0.join("Dd")).expect("moved");
    lower_steps(&room, AA_NAT);
    for below in [["Bb", "Dd"], ["Dd", "Bb"]] {
        let handed = vec![
            ("Aa", Vec::new()),
            ("Bb", vec![("Bb.Top", BB.to_string())]),
            ("Cc", vec![("Cc.Top", CC.to_string())]),
        ];
        let c = step_as(&room, "Cc", &["Cc.Top"], handed, &below, false);
        let top = c.module("Cc.Top").expect("reported").verdict();
        assert_eq!(top, crate::session::Verdict::StepLimit, "{}", brief(&c));
    }
}

/// A lower step's module that reaches no part is checked from its text where its file cannot be taken: here `Bb.Free`, which the top step is
/// handed with a comment more than the lower step saw. On a small stack one declaration of it meets the limit. The module is not
/// stopped, and gets no file. `Bb.Top`, a lower step's file that reaches parts and imports it, can then not be used. That is no fault
/// of any text: its verdict, and that of what imports it, is the limit's, and nobody is told to run the lower steps again. With room
/// the same check accepts all.
#[test]
fn a_limit_at_a_declaration_below_is_no_fault_of_what_imports_it() {
    use crate::elab::error::Limit;
    use crate::session::Verdict;
    // (deep enough for the elaborator to run out of 2 MiB, and not for the reader, which would stop the module: 100 levels pass, and at
    // 800 the reader stops)
    let deep = format!("{}o{}", "up (".repeat(600), ")".repeat(600));
    let free = format!(
        "pub data M : Type 0 where\n  o : M\n  n : M → M\n\nabbrev up : M → M\nup m = n m\n\nabbrev pub deep : M\ndeep = {deep}\n"
    );
    let bb_top = BB.replace("from Aa.Nat use N", "from Aa.Nat use N\nfrom Bb.Free use M");
    let bb = |free: String| vec![("Bb.Free", free), ("Bb.Top", bb_top.clone())];
    let room = Room::new("a-declaration-at-a-limit");
    let a = step(
        &room,
        "Aa",
        &["Aa.Nat", "Aa.More"],
        vec![("Aa", aa(AA_NAT))],
        &[],
    );
    assert!(a.accepted(), "{}", brief(&a));
    let handed = vec![("Aa", aa(AA_NAT)), ("Bb", bb(free.clone()))];
    let b = step(&room, "Bb", &["Bb.Free", "Bb.Top"], handed, &["Aa"]);
    assert!(b.accepted(), "{}", brief(&b));
    let top = || {
        let handed = vec![
            ("Aa", Vec::new()),
            ("Bb", bb(format!("-- a comment\n{free}"))),
            ("Cc", vec![("Cc.Top", CC.to_string())]),
        ];
        step(&room, "Cc", &["Cc.Top"], handed, &["Bb"])
    };
    STACK_NOW.set(Some(2 << 20));
    let c = top();
    STACK_NOW.set(None);
    let of = |name: &str| (c.modules.iter().find(|m| m.name == name)).expect("reported");
    let limits: Vec<_> = (of("Bb.Free").decls.iter().flat_map(|d| &d.errors))
        .map(|e| e.limit)
        .collect();
    assert!(of("Bb.Free").stopped.is_none(), "{}", brief(&c));
    assert_eq!(limits, [Some(Limit::Stack)], "{}", brief(&c));
    let stop = of("Bb.Top").stopped.as_ref().expect("it is stopped");
    assert_eq!(stop.limit, Some(Limit::Stack), "{}", brief(&c));
    assert!(!brief(&c).contains(" again"), "{}", brief(&c));
    let verdicts: Vec<_> = (c.modules.iter().filter(|m| !m.accepted()))
        .map(|m| (m.name.as_str(), m.verdict()))
        .collect();
    assert_eq!(
        verdicts,
        ["Bb.Free", "Bb.Top", "Cc.Top"].map(|name| (name, Verdict::OutOfStack))
    );
    let c = top();
    assert!(c.accepted(), "{}", brief(&c));
}

/// And so through a sound module between the two. `Bb.Mid` imports `Bb.Free`, names nothing of it that met the limit, and is admitted
/// whole. It gets no file all the same, since a file states the hash of each import's, and `Bb.Free` has none. `Bb.Top`, which imports
/// `Bb.Mid` alone, can then not be used, and that too is the limit's doing.
#[test]
fn a_limit_below_travels_through_a_sound_module() {
    use crate::elab::error::Limit;
    use crate::session::Verdict;
    let deep = format!("{}o{}", "up (".repeat(600), ")".repeat(600));
    let free = format!(
        "pub data M : Type 0 where\n  o : M\n  n : M → M\n\nabbrev up : M → M\nup m = n m\n\nabbrev pub deep : M\ndeep = {deep}\n"
    );
    let mid = "from Bb.Free use M, o\n\nabbrev pub small : M\nsmall = o\n".to_string();
    let bb_top = BB.replace(
        "from Aa.Nat use N",
        "from Aa.Nat use N\nfrom Bb.Mid use small",
    );
    let bb = |free: String| {
        vec![
            ("Bb.Free", free),
            ("Bb.Mid", mid.clone()),
            ("Bb.Top", bb_top.clone()),
        ]
    };
    let room = Room::new("a-limit-through-a-sound-module");
    let a = step(
        &room,
        "Aa",
        &["Aa.Nat", "Aa.More"],
        vec![("Aa", aa(AA_NAT))],
        &[],
    );
    assert!(a.accepted(), "{}", brief(&a));
    let handed = vec![("Aa", aa(AA_NAT)), ("Bb", bb(free.clone()))];
    let b = step(
        &room,
        "Bb",
        &["Bb.Free", "Bb.Mid", "Bb.Top"],
        handed,
        &["Aa"],
    );
    assert!(b.accepted(), "{}", brief(&b));
    let top = || {
        let handed = vec![
            ("Aa", Vec::new()),
            ("Bb", bb(format!("-- a comment\n{free}"))),
            ("Cc", vec![("Cc.Top", CC.to_string())]),
        ];
        step(&room, "Cc", &["Cc.Top"], handed, &["Bb"])
    };
    STACK_NOW.set(Some(2 << 20));
    let c = top();
    STACK_NOW.set(None);
    let of = |name: &str| (c.modules.iter().find(|m| m.name == name)).expect("reported");
    assert!(of("Bb.Mid").accepted(), "{}", brief(&c));
    let stop = of("Bb.Top").stopped.as_ref().expect("it is stopped");
    assert_eq!(stop.limit, Some(Limit::Stack), "{}", brief(&c));
    assert!(!brief(&c).contains(" again"), "{}", brief(&c));
    let verdicts: Vec<_> = (c.modules.iter().filter(|m| !m.accepted()))
        .map(|m| (m.name.as_str(), m.verdict()))
        .collect();
    assert_eq!(
        verdicts,
        ["Bb.Free", "Bb.Top", "Cc.Top"].map(|name| (name, Verdict::OutOfStack))
    );
    let c = top();
    assert!(c.accepted(), "{}", brief(&c));
}

/// A module with an error of its own is not excused by a limit below it. `Bb.Mid` is as above, but for a declaration that is wrong. What
/// imports it is told of errors, and the verdict is the user's.
#[test]
fn an_error_of_its_own_is_not_excused_by_a_limit_below() {
    use crate::session::Verdict;
    let deep = format!("{}o{}", "up (".repeat(600), ")".repeat(600));
    let free = format!(
        "pub data M : Type 0 where\n  o : M\n  n : M → M\n\nabbrev up : M → M\nup m = n m\n\nabbrev pub deep : M\ndeep = {deep}\n"
    );
    let sound = "from Bb.Free use M, o\n\nabbrev pub small : M\nsmall = o\n".to_string();
    let wrong = format!("{sound}\nabbrev pub wrong : M\nwrong = M\n");
    let bb_top = BB.replace(
        "from Aa.Nat use N",
        "from Aa.Nat use N\nfrom Bb.Mid use small",
    );
    let bb = |free: String, mid: &str| {
        vec![
            ("Bb.Free", free),
            ("Bb.Mid", mid.to_string()),
            ("Bb.Top", bb_top.clone()),
        ]
    };
    let room = Room::new("an-error-of-its-own");
    let a = step(
        &room,
        "Aa",
        &["Aa.Nat", "Aa.More"],
        vec![("Aa", aa(AA_NAT))],
        &[],
    );
    assert!(a.accepted(), "{}", brief(&a));
    let handed = vec![("Aa", aa(AA_NAT)), ("Bb", bb(free.clone(), &sound))];
    let b = step(
        &room,
        "Bb",
        &["Bb.Free", "Bb.Mid", "Bb.Top"],
        handed,
        &["Aa"],
    );
    assert!(b.accepted(), "{}", brief(&b));
    let handed = vec![
        ("Aa", Vec::new()),
        ("Bb", bb(format!("-- a comment\n{free}"), &wrong)),
        ("Cc", vec![("Cc.Top", CC.to_string())]),
    ];
    STACK_NOW.set(Some(2 << 20));
    let c = step(&room, "Cc", &["Cc.Top"], handed, &["Bb"]);
    STACK_NOW.set(None);
    let of = |name: &str| (c.modules.iter().find(|m| m.name == name)).expect("reported");
    for name in ["Bb.Mid", "Bb.Top"] {
        assert_eq!(
            of(name).verdict(),
            Verdict::RejectedUser,
            "{name}: {}",
            brief(&c)
        );
    }
}

/// Over a data type `M` with `a` and `b`: under a step limit below the default it counts as stopped at that limit ([`crate::tests::feels`]).
pub(super) const FEELS: &str = "\nfeels_the_steps : M\nfeels_the_steps = a\n";

/// Under a step limit below the default it counts as stopped at the stack, which no file states ([`crate::tests::feels`]).
const FEELS_THE_STACK: &str = "\nfeels_the_stack : M\nfeels_the_stack = a\n";

/// A limit that a module only FEELS is told upward as that limit. Every step runs under one small step limit. The lower step sees `Bb.Free` as a
/// bare data type. The top step is handed it with [`FEELS_THE_STACK`] below, so it checks it from its text. Then all of `Bb.Free` is admitted, and it gets no checked file, since what it
/// holds is known for this limit alone. So the lower step's file of `Bb.Top`, which imports it, cannot be used. No text is at fault, and to
/// run the lower steps again would not help: a higher limit does. (Once the verdict was the user's.)
#[test]
fn a_limit_that_is_only_felt_is_told_upward_as_that_limit() {
    use crate::elab::error::Limit;
    use crate::session::Verdict;
    let data = "pub data M : Type 0 where\n  a b : M\n";
    let bb_top = BB.replace("from Aa.Nat use N", "from Aa.Nat use N\nfrom Bb.Free use M");
    let bb = |free: String| vec![("Bb.Free", free), ("Bb.Top", bb_top.clone())];
    // all three steps under the step limit `steps`, or the default; `None` if a lower step is not accepted
    let under = |steps: Option<u64>, feels: &str| {
        let room = Room::new(&format!("a-limit-that-is-only-felt-{steps:?}"));
        STEPS_NOW.set(steps);
        let a = step(
            &room,
            "Aa",
            &["Aa.Nat", "Aa.More"],
            vec![("Aa", aa(AA_NAT))],
            &[],
        );
        let handed = vec![("Aa", aa(AA_NAT)), ("Bb", bb(data.to_string()))];
        let b = step(&room, "Bb", &["Bb.Free", "Bb.Top"], handed, &["Aa"]);
        let c = (a.accepted() && b.accepted()).then(|| {
            let handed = vec![
                ("Aa", Vec::new()),
                ("Bb", bb(format!("{data}{feels}"))),
                ("Cc", vec![("Cc.Top", CC.to_string())]),
            ];
            step(&room, "Cc", &["Cc.Top"], handed, &["Bb"])
        });
        STEPS_NOW.set(None);
        c
    };
    // (where the limit is only felt is looked for: each limit is a tenth above the last)
    let only_felt = |feels: &str| {
        let limits = std::iter::successors(Some(2_000u64), |l| Some(l + l / 10));
        let limits = limits.take_while(|l| *l < 1_000_000);
        let felt = |c: &LibraryChecked| {
            let free = (c.modules.iter().find(|m| m.name == "Bb.Free")).expect("reported");
            free.accepted() && free.group_records.iter().any(|g| g.felt_the_limit)
        };
        (limits.filter_map(|l| under(Some(l), feels)).find(felt))
            .expect("at some limit it is only felt")
    };
    // (a file states the step limit, so to feel that one costs nothing)
    let c = only_felt(FEELS);
    assert!(c.accepted(), "{}", brief(&c));
    let c = only_felt(FEELS_THE_STACK);
    let of = |name: &str| (c.modules.iter().find(|m| m.name == name)).expect("reported");
    let stop = of("Bb.Top").stopped.as_ref().expect("it is stopped");
    assert_eq!(stop.limit, Some(Limit::Stack), "{}", brief(&c));
    assert!(!brief(&c).contains(" again"), "{}", brief(&c));
    let verdicts: Vec<_> = (c.modules.iter().filter(|m| !m.accepted()))
        .map(|m| (m.name.as_str(), m.verdict()))
        .collect();
    assert_eq!(
        verdicts,
        ["Bb.Top", "Cc.Top"].map(|name| (name, Verdict::OutOfStack))
    );
    // with room the same hand-over goes through
    let c = under(None, FEELS_THE_STACK).expect("the lower steps are accepted");
    assert!(c.accepted(), "{}", brief(&c));
}

/// A step whose own module only feels a limit is accepted, and writes no checked file of it and no parts. It tells its host so, with the
/// module and the limit ([`LibraryChecked::carried`]): the host is the one that can run the step again with more room, or hand the steps
/// above the library whole.
#[test]
fn a_step_that_only_feels_a_limit_tells_its_host_which() {
    let data = format!("pub data M : Type 0 where\n  a b : M\n{FEELS_THE_STACK}");
    let bb_top = BB.replace("from Aa.Nat use N", "from Aa.Nat use N\nfrom Bb.Free use M");
    let under = |steps: u64| {
        let room = Room::new(&format!("a-step-that-only-feels-a-limit-{steps}"));
        STEPS_NOW.set(Some(steps));
        let a = step(
            &room,
            "Aa",
            &["Aa.Nat", "Aa.More"],
            vec![("Aa", aa(AA_NAT))],
            &[],
        );
        let bb = vec![("Bb.Free", data.to_string()), ("Bb.Top", bb_top.clone())];
        let mut handed = vec![("Aa", aa(AA_NAT)), ("Bb", bb)];
        let roots = ["Bb.Free", "Bb.Top"];
        let b = step(&room, "Bb", &roots, handed.clone(), &["Aa"]);
        handed.push(("Cc", vec![("Cc.Top", CC.to_string())]));
        let c = step(&room, "Cc", &["Cc.Top"], handed, &["Aa", "Bb"]);
        STEPS_NOW.set(None);
        (a.accepted() && b.accepted() && c.accepted()).then_some([b, c])
    };
    // (where the limit is only felt is looked for: each limit is a tenth above the last)
    let limits =
        std::iter::successors(Some(2_000u64), |l| Some(l + l / 10)).take_while(|l| *l < 1_000_000);
    let [b, c] = (limits.filter_map(under))
        .find(|[b, _]| matches!(b.carried, Some(Err(_))))
        .expect("at some limit the step is accepted and writes no parts");
    let (Some(Err(why)), Some(Err(above))) = (&b.carried, &c.carried) else {
        panic!("the step above wrote parts")
    };
    let felt = |m| b.module(m).expect("reported").limit_felt.is_some();
    assert_eq!(["Bb.Free", "Bb.Top"].map(felt), [true, false]);
    // (the step above checks the module again, and names it too)
    assert_eq!(why, above);
    assert_eq!(
        why,
        "no parts were written: no checked file could be written for module Bb.Free: FeltTheLimit: its check came close to a limit of this run (`stack`), so what it holds is known for this limit alone; a run with more room can write the file"
    );
}

/// A step's own module meets the byte budget. It has a file, and the steps above take that under the same budget. Under a larger one nothing is taken that rests on it: here `Cc` gets
/// nothing of `Aa`, since only a body that is left out names it. So too where `Bb` was first checked by a run that carries nothing, and where `Aa` is the archive of such a run.
#[test]
fn what_rests_on_a_module_that_met_the_byte_budget_serves_that_budget_alone() {
    fn build(top: u64, kept: bool, carries: bool) {
        let text = |name: &str, body: &str| {
            format!("from Lib use U, u\n\npub {name} : U\n{name} = {body}\n")
        };
        let aa = vec![
            ("Aa.Free", text("feels_the_bytes", "u")),
            ("Aa.Mid", text("mid", "Aa.Free.feels_the_bytes")),
        ];
        let bb = vec![("Bb.Top", text("b", "Aa.Mid.mid"))];
        let cc = vec![("Cc.Top", text("c", "Bb.Top.b"))];
        let room = Room::new("met-bytes-below");
        GIB_NOW.set(2);
        let handed = vec![("Aa", aa.clone())];
        let a = step_as(&room, "Aa", &["Aa.Mid"], handed, &[], carries);
        let handed = || vec![("Aa", aa.clone()), ("Bb", bb.clone())];
        if kept {
            step_as(&room, "Bb", &["Bb.Top"], handed(), &["Aa"], false);
        }
        SHOWS.set(Some("Aa.Mid"));
        let b = step(&room, "Bb", &["Bb.Top"], handed(), &["Aa"]);
        SHOWS.set(None);
        // (a part says so too, also when it is joined with one that does not)
        let part = std::fs::read(room.0.join("Bb/carried/Aa.Mid.oantt")).expect("carried");
        let word = part
            .windows(6)
            .position(|it| it == b" alone")
            .expect("said");
        let silent = [&part[..word], &part[word + 6..]].concat();
        let silent = crate::artifact::resealed(&silent).expect("a part");
        let both =
            crate::carried::joined(&[(silent.into(), 0), (part.into(), 1)]).expect("they agree");
        let head = crate::artifact::Header::parse(&both).expect("a head");
        assert!(head.made_under.iter().all(|it| it.bytes_alone));
        let free = b.module("Aa.Free").expect("reported");
        assert!(free.origin.taken_from_its_file().is_some());
        assert!(a.accepted() && matches!(b.carried, Some(Ok(_))));
        GIB_NOW.set(top);
        let handed = vec![("Aa", Vec::new()), ("Bb", bb.clone()), ("Cc", cc)];
        let c = step(&room, "Cc", &["Cc.Top"], handed, &["Bb"]);
        GIB_NOW.set(8);
        assert_eq!(c.accepted(), top == 2, "{top}, {kept}: {}", brief(&c));
    }
    for (top, kept) in [(2, false), (3, false), (2, true), (3, true)] {
        build(top, kept, true);
    }
    super::below::archive::over_archives(&[|| build(2, false, false), || build(3, false, false)]);
}

/// Where the library below is handed over too, its plug-in supplies its modules, their own checked files are taken, and
/// the parts of them are not looked at: all of a module is there. So also where a part lies at the place of the module's own
/// checked file: it is passed over, and the module is checked from its text.
#[test]
fn a_module_that_is_at_hand_is_not_taken_from_a_part() {
    SESSION_WANTED.set(true);
    for misplaced in [false, true] {
        let room = Room::new(&format!("at-hand-{misplaced}"));
        lower_steps(&room, AA_NAT);
        if misplaced {
            let part = room.0.join("Bb").join("carried").join("Aa.Nat.oantt");
            std::fs::copy(part, room.0.join("Aa").join("Aa.Nat.oantt")).expect("copied");
        }
        let c = step(
            &room,
            "Cc",
            &["Cc.Top"],
            vec![
                ("Aa", aa(AA_NAT)),
                ("Bb", vec![("Bb.Top", BB.to_string())]),
                ("Cc", vec![("Cc.Top", CC.to_string())]),
            ],
            &["Bb", "Aa"],
        );
        assert!(c.accepted(), "{misplaced}: {}", brief(&c));
        let holds = |name: &str| c.globals.lookup(name).is_some();
        assert!(
            holds("Aa.Nat.unread") && holds("Aa.More.idle"),
            "{misplaced}"
        );
        let loaded = matches!(
            c.module("Aa.Nat").expect("reported").origin,
            ModuleOrigin::Artifact { .. }
        );
        assert_eq!(loaded, !misplaced);
    }
}

/// What `Bb` passes on by `pub use` can be named above it, and comes with what stands under it: `Cc` matches on a data type of `Aa`
/// by its constructors, which takes the type's derived definitions, and projects a field of a record of `Aa`.
#[test]
fn what_is_passed_on_comes_with_what_stands_under_it() {
    let room = Room::new("passed-on");
    let nat = format!("{AA_NAT}\npub record Pair : Type 0 where\n  pub fst : N\n  pub snd : N\n");
    let a = step(
        &room,
        "Aa",
        &["Aa.Nat", "Aa.More"],
        vec![("Aa", aa(&nat))],
        &[],
    );
    assert!(a.accepted(), "{}", brief(&a));
    let bb = "pub from Aa.Nat use N, z, s, Pair\n\nabbrev pub both : Pair\nboth = record { fst = z ; snd = s z }\n";
    let b = step(
        &room,
        "Bb",
        &["Bb.Top"],
        vec![("Aa", aa(&nat)), ("Bb", vec![("Bb.Top", bb.to_string())])],
        &["Aa"],
    );
    assert!(b.accepted(), "{}", brief(&b));
    let cc = "from Bb.Top use N, z, s, Pair, both\n\nabbrev pub Path : (A : Type 0) → A → A → Type 0\nPath A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\nabbrev pub pred : N → N\npred z = z\npred (s n) = n\n\nabbrev pub p : Path N (pred both.snd) z\np = λ i. z\n";
    let c = step(
        &room,
        "Cc",
        &["Cc.Top"],
        vec![
            ("Aa", Vec::new()),
            ("Bb", vec![("Bb.Top", bb.to_string())]),
            ("Cc", vec![("Cc.Top", cc.to_string())]),
        ],
        &["Bb"],
    );
    assert!(c.accepted(), "{}", brief(&c));
    let origin = &c.module("Bb.Top").expect("reported").origin;
    assert!(
        matches!(origin, ModuleOrigin::Artifact { .. }),
        "{origin:?}"
    );
}

/// The same with modules that their plug-in FILLS with groups, four steps high. Each step is handed the step below it alone: what
/// `Cc` carries of `Aa` it has from `Bb`'s parts, and `Dd` has it from `Cc`'s.
#[test]
fn filled_modules_come_as_parts_and_are_carried_on() {
    let room = Room::new("filled");
    let aa_all = || {
        let mut all = aa(AA_NAT);
        all.push(("Aa.Gen", "filled: g : Aa.Nat.N = Aa.More.two".to_string()));
        all
    };
    // (nothing can be named through a part, so `Cc` has the type's name from a module of `Bb` that passes it on)
    let bb = || {
        vec![
            ("Bb.Gen", "filled: h : Aa.Nat.N = Aa.Gen.g".to_string()),
            ("Bb.Api", "pub from Aa.Nat use N\n".to_string()),
        ]
    };
    let cc = || vec![("Cc.Gen", "filled: k : Bb.Api.N = Bb.Gen.h".to_string())];
    // (a proof by computation: it opens `k`, `h`, `g`, `two` and `one`)
    let dd = "from Cc.Gen use k\n\nabbrev pub Path : (A : Type 0) → A → A → Type 0\nPath A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\nabbrev pub same : Path _ k k\nsame = λ i. k\n";
    let a = step(&room, "Aa", &["Aa.Gen"], vec![("Aa", aa_all())], &[]);
    assert!(a.accepted(), "{}", brief(&a));
    let b = step(
        &room,
        "Bb",
        &["Bb.Gen", "Bb.Api"],
        vec![("Aa", aa_all()), ("Bb", bb())],
        &["Aa"],
    );
    assert!(b.accepted(), "{}", brief(&b));
    let all_of_aa = ["Aa.Gen", "Aa.More", "Aa.Nat"].map(str::to_string).to_vec();
    assert_eq!(b.carried, Some(Ok(all_of_aa.clone())));
    let c = step(
        &room,
        "Cc",
        &["Cc.Gen"],
        vec![("Aa", Vec::new()), ("Bb", bb()), ("Cc", cc())],
        &["Bb"],
    );
    assert!(c.accepted(), "{}", brief(&c));
    let of_bb = ["Bb.Api", "Bb.Gen"].map(str::to_string).to_vec();
    assert_eq!(c.carried, Some(Ok([all_of_aa, of_bb].concat())));
    let d = step(
        &room,
        "Dd",
        &["Dd.Top"],
        vec![
            ("Aa", Vec::new()),
            ("Bb", Vec::new()),
            ("Cc", cc()),
            ("Dd", vec![("Dd.Top", dd.to_string())]),
        ],
        &["Cc"],
    );
    assert!(d.accepted(), "{}", brief(&d));
    let holds = |name: &str| d.globals.lookup(name).is_some();
    assert!(holds("Aa.Gen.g") && holds("Aa.Nat.one") && !holds("Aa.Nat.unread"));
    // a part of a module says the same whether its writer had the module whole or as a part
    for part in ["Aa.Gen.oantt", "Aa.More.oantt", "Aa.Nat.oantt"] {
        let of = |step: &str| {
            std::fs::read(room.0.join(step).join("carried").join(part)).expect("a part")
        };
        assert!(of("Bb") == of("Cc"), "{part}");
    }
}

/// The members of a cached set wait until the set is taken: also under plug-ins, in a step that carries, for a filled module, and where they lie in parts.
#[test]
fn a_sets_members_wait_until_the_set_is_taken_or_handed_on() {
    let one = |x: &str| {
        format!(
            "from Aa.C use C\n\npub data T : Type 0 where\n  t : T\n\ninstance abbrev pub {x} : C T\n{x} = record {{ v = t }}\n\nabbrev pub got : ⦃c : C T⦄ → T\ngot ⦃c⦄ = c.v\n\nabbrev pub u : T\nu = t\n"
        )
    };
    let sets = "pub from Aa.One use T, got\n\npub instances all = (Aa.One.one, Aa.Two.two)\n\npub ruleset rules = (Aa.Two.u)\n\nabbrev pub k : Type 0\nk = T\n";
    let aa = || {
        let class = "pub record C (A : Type 0) : Type 0 where\n  pub v : A\n";
        let all = [("Aa.C", class), ("Aa.Sets", sets)].map(|(n, s)| (n, s.to_string()));
        Vec::from_iter(
            all.into_iter()
                .chain([("Aa.One", one("one")), ("Aa.Two", one("two"))]),
        )
    };
    let went = |c: &LibraryChecked| {
        assert!(c.accepted() && c.first_attempt.is_none(), "{}", brief(c));
        c.globals.lookup_data("Aa.Two.T").is_some()
    };
    for (k, (top, takes)) in [
        ("from Aa.Sets use k\n\npub x : Type 0\nx = k\n", false),
        ("pub from Aa.Sets use all\n", true),
        ("pub instances h = (Aa.Sets.all)\n", true),
        ("mod In where\n  ruleset h = (Aa.Sets.rules)\n", true),
        ("mod In where\n  ruleset h = (Aa.Two.u)\n", true),
        ("filled: x : Aa.One.T = Aa.One.got uses Aa.Sets.all", true),
        ("filled: x : Aa.One.T = Aa.One.u uses Aa.Sets.k", false),
    ]
    .into_iter()
    .enumerate()
    {
        AS_TEXTS.set(if top.starts_with("mod") { &["Bb"] } else { &[] });
        let run = |room: &Room| {
            let bb = vec![("Bb.Top", top.to_string())];
            let handed = vec![("Aa", aa()), ("Bb", bb)];
            let took = went(&step(room, "Bb", &["Bb.Top"], handed, &["Aa"]));
            (took, files(&room.0.join("Bb/carried")))
        };
        let [lean, full] = ["lean", "full"].map(|it| Room::new(&format!("set-{it}-{k}")));
        for room in [&lean, &full] {
            went(&step(room, "Aa", &["Aa.Sets"], vec![("Aa", aa())], &[]));
        }
        let (made, kept) = (run(&lean), run(&lean));
        SESSION_WANTED.set(true);
        let whole = run(&full);
        SESSION_WANTED.set(false);
        assert_eq!((made.0, kept.0), (takes, takes), "{top}");
        assert!(made.1 == whole.1 && kept.1 == whole.1, "{top}");
    }
    AS_TEXTS.set(&[]);
    let room = Room::new("set-over-parts");
    let bb = || vec![("Bb.Sets", sets.to_string())];
    went(&step(&room, "Aa", &["Aa.Sets"], vec![("Aa", aa())], &[]));
    let handed = vec![("Aa", aa()), ("Bb", bb())];
    went(&step(&room, "Bb", &["Bb.Sets"], handed, &["Aa"]));
    for (top, takes) in [
        ("from Bb.Sets use k\n\npub x : Type 0\nx = k\n", false),
        ("from Bb.Sets use T, got, all\n\npub x : T\nx = got\n", true),
    ] {
        let cc = vec![("Cc.Top", top.to_string())];
        let handed = vec![("Aa", Vec::new()), ("Bb", bb()), ("Cc", cc)];
        let c = step_as(&room, "Cc", &["Cc.Top"], handed, &["Bb"], false);
        assert_eq!(went(&c), takes, "{top}");
    }
}

/// A module that a kept file has only seen gets the part that it got when the file was made.
#[test]
fn a_part_of_a_module_that_was_only_seen_keeps_its_bytes() {
    let aa = |s1: &str| {
        let h = "from Aa.C use U\n\npub e : (y : U) → Path U y y\ne y = λ j. y\n";
        let s0 = "pub from Aa.C use U\n\npub ruleset r = (Aa.H.e)\n\npub v : U\nv = U.u\n";
        let c = "pub data U : Type 0 where\n  u : U\n";
        let all = [("Aa.C", c), ("Aa.H", h), ("Aa.S0", s0), ("Aa.S1", s1)];
        Vec::from(all.map(|(name, text)| (name, text.to_string())))
    };
    let s = "pub ruleset s = (Aa.H.e)\n";
    for (k, names_it) in ["pub ruleset r = (Aa.S0.r)\n", "w : Aa.C.U\nw = Aa.S0.v\n"]
        .into_iter()
        .enumerate()
    {
        let (room, s1) = (Room::new(&format!("only-seen-{k}")), [s, names_it].concat());
        step(&room, "Aa", &["Aa.S1"], vec![("Aa", aa(&s1))], &[]);
        let top = "pub from Aa.C use U\n\npub ruleset t = (Aa.S1.s)\n";
        let [made, kept] = [(); 2].map(|()| {
            let handed = vec![("Aa", aa(&s1)), ("Ee", vec![("Ee.S", top.to_string())])];
            assert!(step(&room, "Ee", &["Ee.S"], handed, &["Aa"]).accepted());
            files(&room.0.join("Ee/carried"))
        });
        assert!(made == kept, "{names_it}");
    }
}

/// A module under no plug-in's root that imports a lower module under one: a later step would be handed the first and not the
/// second. What such a module mentions is not followed, so the step writes no parts, and says why.
#[test]
fn a_text_module_over_a_lower_plugins_module_stops_the_carrying() {
    let room = Room::new("text-over");
    let aa = || {
        vec![(
            "Aa.Base",
            "pub data B : Type 0 where\n  b : B\n".to_string(),
        )]
    };
    let a = step(&room, "Aa", &["Aa.Base"], vec![("Aa", aa())], &[]);
    assert!(a.accepted(), "{}", brief(&a));
    let bb = "from Over use c\nfrom Aa.Base use B\n\nabbrev pub d : B\nd = c\n";
    let b = step(
        &room,
        "Bb",
        &["Bb.Top"],
        vec![("Aa", aa()), ("Bb", vec![("Bb.Top", bb.to_string())])],
        &["Aa"],
    );
    assert!(b.accepted(), "{}", brief(&b));
    let why = b.carried.expect("it was asked").expect_err("no parts");
    assert!(
        why.contains("module Over") && why.contains("imports Aa.Base"),
        "{why}"
    );
    assert!(!room.0.join("Bb").join("carried").exists());
}

/// A file that the check's OWN cache directory has kept from an earlier run is a second snapshot by design, so it is held to what it
/// read of a module that came as a part. `Cc`'s proof computes through `Bb`'s `three` down to the body of `Aa.Nat.one`. That body is
/// edited; the steps for `Aa` and `Bb` run again and pass, and of all that `Cc` is handed only `Bb`'s part of `Aa.Nat` moves. The step for
/// `Cc`, run again over its own directory, checks its module again and refuses the proof, as a check from nothing does. The test runs that step
/// both ways, since one that does not carry could leave its kept file unopened.
#[test]
fn a_kept_file_of_the_checks_own_is_held_to_what_it_read_of_a_part() {
    for carries in [true, false] {
        a_kept_file_is_held(carries);
    }
}

fn a_kept_file_is_held(carries: bool) {
    let bb =
        "pub from Aa.Nat use N, z, s\nfrom Aa.More use two\n\nabbrev pub three : N\nthree = two\n";
    let cc = "from Bb.Top use N, z, s, three\n\nabbrev pub Path : (A : Type 0) → A → A → Type 0\nPath A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\npub computed : Path N three (s (s z))\ncomputed = λ i. s (s z)\n";
    let steps = |room: &Room, nat: &str| {
        let a = step(
            room,
            "Aa",
            &["Aa.Nat", "Aa.More"],
            vec![("Aa", aa(nat))],
            &[],
        );
        assert!(a.accepted(), "{}", brief(&a));
        let b = step(
            room,
            "Bb",
            &["Bb.Top"],
            vec![("Aa", aa(nat)), ("Bb", vec![("Bb.Top", bb.to_string())])],
            &["Aa"],
        );
        assert!(b.accepted(), "{}", brief(&b));
        step_as(
            room,
            "Cc",
            &["Cc.Top"],
            vec![
                ("Aa", Vec::new()),
                ("Bb", vec![("Bb.Top", bb.to_string())]),
                ("Cc", vec![("Cc.Top", cc.to_string())]),
            ],
            &["Bb"],
            carries,
        )
    };
    let edited = AA_NAT.replace("one = s z", "one = s (s z)");
    assert_ne!(edited, AA_NAT);
    let from_nothing = steps(&Room::new(&format!("kept-fresh-{carries}")), &edited);
    assert!(
        !from_nothing.accepted(),
        "PREMISE: after the edit the proof is false"
    );
    let room = Room::new(&format!("kept-{carries}"));
    let first = steps(&room, AA_NAT);
    assert!(first.accepted(), "{}", brief(&first));
    // (the control: with nothing edited the kept file is taken)
    let again = steps(&room, AA_NAT);
    let origin = &again.module("Cc.Top").expect("reported").origin;
    assert!(
        matches!(origin, ModuleOrigin::Artifact { .. }),
        "{origin:?}"
    );
    let after = steps(&room, &edited);
    assert!(!after.accepted(), "{carries}: a stale proof was kept");
}

/// What a check is handed from lower steps need not come from one state of the sources. Here it does not. In the first snapshot
/// `x = z`. In the second `x = s z`, and a lemma `y` says that `x` is `s z`. `Bb` was checked over the first and mentions `x`; `Bd` was checked
/// over the second and passes `y` on. Each step is honest, and no byte is forged. `Cc` is handed both. With the first snapshot's `x`
/// beside the second's `y` it could prove that `z` is `s z`, and did, until two copies were compared.
#[test]
fn two_parts_that_differ_in_what_both_hold_are_refused() {
    let path = "abbrev pub Path : (A : Type 0) → A → A → Type 0\nPath A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\n";
    let snapshot = |x: &str, lemma: &str| {
        let mut all = aa(AA_NAT);
        all.push((
            "Aa.Base",
            format!("from Aa.Nat use N, z, s\n\n{path}abbrev pub x : N\nx = {x}\n{lemma}"),
        ));
        all
    };
    let bb = "pub from Aa.Nat use N, z, s\npub from Aa.Base use Path\nfrom Aa.Base use x\n\nabbrev pub mine : N\nmine = x\n";
    let bd = "pub from Aa.Base use y\n";
    let cc =
        "from Bb.Top use N, z, s, Path\nfrom Bd.Top use y\n\npub bad : Path N z (s z)\nbad = y\n";
    let verdict = |tag: &str, bb: &str, below: [&str; 2]| {
        let room = Room::new(tag);
        for (own, top, text, aa) in [
            ("Bb", "Bb.Top", bb, snapshot("z", "")),
            (
                "Bd",
                "Bd.Top",
                bd,
                snapshot("s z", "\npub y : Path N x (s z)\ny = λ i. s z\n"),
            ),
        ] {
            let a = step(&room, "Aa", &["Aa.Base"], vec![("Aa", aa.clone())], &[]);
            assert!(a.accepted(), "{}", brief(&a));
            let b = step(
                &room,
                own,
                &[top],
                vec![("Aa", aa), (own, vec![(top, text.to_string())])],
                &["Aa"],
            );
            assert!(b.accepted(), "{}", brief(&b));
        }
        let c = step(
            &room,
            "Cc",
            &["Cc.Top"],
            vec![
                ("Aa", Vec::new()),
                ("Bb", vec![("Bb.Top", bb.to_string())]),
                ("Bd", vec![("Bd.Top", bd.to_string())]),
                ("Cc", vec![("Cc.Top", cc.to_string())]),
            ],
            &below,
        );
        (c.accepted(), brief(&c))
    };
    let (first, second) = (
        verdict("mix-0", bb, ["Bb", "Bd"]),
        verdict("mix-1", bb, ["Bd", "Bb"]),
    );
    // (both hold `x`, and differ in it: in whichever order they are listed, neither is used)
    for refused in [first, second] {
        assert!(!refused.0);
        let words = "two of them carry different copies of Aa.Base.x";
        assert!(refused.1.contains(words), "{}", refused.1);
    }
    // (so also where `Bb` has opened `x`)
    let opened = format!("{bb}\npub held : Path N x z\nheld = λ i. z\n");
    let caught = verdict("mix-2", &opened, ["Bd", "Bb"]);
    assert!(!caught.0);
    assert!(caught.1.contains("disagree"), "{}", caught.1);
}

/// A carried item is taken only where all that it rests on is what it was where it was checked, and that reaches outside the parts. A lemma of
/// `Aa` computes down to the body of `Lib.v`, an item of a module that every step has for itself. That body is edited, and the step for `Cc`
/// is run alone, over what the steps for `Aa` and `Bb` wrote before the edit. The lemma is false now. There is one copy of everything, and no
/// checked file that `Cc` is handed read `v`: what catches it is the hash that the lemma's cluster states.
#[test]
fn a_part_is_held_to_what_its_items_rest_on_outside_the_parts() {
    let room = Room::new("rests");
    let path = "abbrev pub Path : (A : Type 0) → A → A → Type 0\nPath A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\n";
    let aa = || {
        vec![(
            "Aa.Uses",
            format!(
                "pub from Lib use U, u\nfrom Lib use v\n\n{path}abbrev pub w : U\nw = v\n\npub lemma : Path U w u\nlemma = λ i. u\n"
            ),
        )]
    };
    let bb = || vec![("Bb.Top", "pub from Aa.Uses use lemma\n".to_string())];
    let a = step(&room, "Aa", &["Aa.Uses"], vec![("Aa", aa())], &[]);
    assert!(a.accepted(), "{}", brief(&a));
    let b = step(
        &room,
        "Bb",
        &["Bb.Top"],
        vec![("Aa", aa()), ("Bb", bb())],
        &["Aa"],
    );
    assert!(b.accepted(), "{}", brief(&b));
    let top = |tag: &'static str| {
        step(
            &room,
            tag,
            &[["Cc.Top", "Cd.Top"][usize::from(tag == "Cd")]],
            vec![
                ("Aa", Vec::new()),
                ("Bb", bb()),
                (
                    tag,
                    vec![(
                        ["Cc.Top", "Cd.Top"][usize::from(tag == "Cd")],
                        "pub from Bb.Top use lemma\n".to_string(),
                    )],
                ),
            ],
            &["Bb"],
        )
    };
    let before = top("Cc");
    assert!(before.accepted(), "{}", brief(&before));
    LIB_NOW.with(|text| {
        let edited = LIB
            .replace("  u : U\n", "  u : U\n  u2 : U\n")
            .replace("v = u\n", "v = u2\n");
        assert_ne!(edited, LIB);
        *text.borrow_mut() = edited;
    });
    let after = top("Cd");
    assert!(!after.accepted());
    let words = "what Aa.Uses.lemma rests on is not here what it was in the step that carried it";
    assert!(
        brief(&after).contains(words) || brief(&after).contains("rests on is not here"),
        "{}",
        brief(&after)
    );
}

const HEAD: &str = "pub data N : Type 0 where\n  z : N\n  s : N → N\n\nabbrev pub Path : (A : Type 0) → A → A → Type 0\nPath A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\n";

/// `Aa.Base` with two data types declared together, the first under the name `first`, the second with its constructors in the order given; `f` sends
/// the second type's first constructor to `z` and the other to `s z`, and `k` is `ca`.
fn two_types(first: &str, one: &str, two: &str) -> Vec<(&'static str, String)> {
    let text = format!(
        "{HEAD}mutual\n  pub data {first} : Type 0 where\n    p : {first}\n  pub data T2 : Type 0 where\n    {one} : T2\n    {two} : T2\n\nabbrev pub f : T2 → N\nf {one} = z\nf {two} = s z\n\nabbrev pub k : T2\nk = ca\n"
    );
    vec![("Aa.Base", text)]
}

/// A lower step's checked file that reaches a part is taken only where all that its items rest on is what its own step stated. (On each of these
/// roads `Cc` was made to prove that `s z` is `z`, under one rule or another for which recorded reads to ask.) In the first state of `Aa`,
/// `f k` is `z`, and `Bb` proves so. The second state renames the first of two types that are declared together and swaps the constructors of
/// the second: `f` and `k` hash as before, and `f k` is `s z`. `Bb`'s read of the declaration goes by the first type's name, which the second
/// state's parts do not have; its items reach the declaration by the second type's.
#[test]
fn a_lower_steps_file_is_held_to_what_its_items_rest_on() {
    let (one, two) = (
        || two_types("T1", "ca", "cb"),
        || two_types("T0", "cb", "ca"),
    );
    let top = "pub from Aa.Base use N, z, s, Path\nfrom Aa.Base use f, k\n\npub thm : Path N (f k) z\nthm = λ i. z\n";
    let passes = "pub from Aa.Base use N, z, s, Path, f, k\n";
    // (It reads the first type, in an annotation that is compared and dropped, and mentions nothing of it. The annotation stands in a signature: one in
    // a body stays in the term, and the item would mention the type.)
    let reads = "use Aa.Base\nfrom Aa.Base use N, z\n\nabbrev K : Type 0 → Type 0\nK _ = N\n\nabbrev ap : (N → Type 0) → N → Type 0\nap F a = F a\n\npub d : ap (λ (x : K Base.T1). N) z → N\nd = λ x. x\n";
    let cc = "from Bb.Top use N, z, s, Path, thm\n\npub bad : Path N (s z) z\nbad = thm\n";
    let aa = |room: &Room, state: Vec<(&'static str, String)>| {
        let a = step(room, "Aa", &["Aa.Base"], vec![("Aa", state)], &[]);
        assert!(a.accepted(), "{}", brief(&a));
    };
    // (a file for which no hash is stated has its reads of rows, types, bodies and members asked as ever)
    let (a_read, another) = (
        "interface Aa.Base.T1 reads differently",
        "is not here what it was in the step that checked this module",
    );
    let refused = |tag: &str,
                   room: &Room,
                   handed: Vec<(&'static str, Vec<(&'static str, String)>)>,
                   below: &[&str],
                   why: &str| {
        let mut all = vec![("Aa", Vec::new()), ("Cc", vec![("Cc.Top", cc.to_string())])];
        all.extend(handed);
        let c = step(room, "Cc", &["Cc.Top"], all, below);
        assert!(!c.accepted(), "{tag}");
        let said = brief(&c);
        let words = "its checked file, which a lower step of the build wrote, cannot be used";
        // (the directory of a step that wrote no parts is a plain cache: its module is made again, and refused)
        let stopped = said.contains(words) || tag == "rests-2" || tag == "rests-3";
        assert!(stopped && said.contains(why), "{tag}: {said}");
    };
    // Bb's files of the first state beside Bd's parts of the second, and beside the parts of a third step, of the first state, that read
    // what Bb read. Of Bb's folder `carried`: all is there but its parts; nothing is there; its step wrote none.
    for (tag, carries, removed, why) in [
        ("rests-0", true, ".oantt", another),
        ("rests-1", true, "", a_read),
        ("rests-2", false, "", a_read),
    ] {
        let room = Room::new(tag);
        let bb = || vec![("Bb.Top", top.to_string())];
        let bd = || vec![("Bd.Top", passes.to_string())];
        let de = || vec![("De.Top", reads.to_string())];
        aa(&room, one());
        let b = step_as(
            &room,
            "Bb",
            &["Bb.Top"],
            vec![("Aa", one()), ("Bb", bb())],
            &["Aa"],
            carries,
        );
        assert!(b.accepted(), "{}", brief(&b));
        let e = step(
            &room,
            "De",
            &["De.Top"],
            vec![("Aa", one()), ("De", de())],
            &["Aa"],
        );
        assert!(e.accepted(), "{}", brief(&e));
        aa(&room, two());
        let d = step(
            &room,
            "Bd",
            &["Bd.Top"],
            vec![("Aa", two()), ("Bd", bd())],
            &["Aa"],
        );
        assert!(d.accepted(), "{}", brief(&d));
        let carried = room.0.join("Bb").join("carried");
        for (path, _) in files(&carried)
            .into_iter()
            .filter(|(path, _)| path.to_string_lossy().ends_with(removed))
        {
            std::fs::remove_file(carried.join(path)).expect("removed");
        }
        refused(
            tag,
            &room,
            vec![("Bb", bb()), ("Bd", bd())],
            &["Bb", "Bd", "De"],
            why,
        );
    }
    // one directory, every step carrying: one module of Bb was checked before the edit, another alone after it, which takes the first one's file away
    let room = Room::new("rests-3");
    let bb = || vec![("Bb.Top", top.to_string()), ("Bb.Two", passes.to_string())];
    aa(&room, one());
    let b = step(
        &room,
        "Bb",
        &["Bb.Top"],
        vec![("Aa", one()), ("Bb", bb())],
        &["Aa"],
    );
    assert!(b.accepted(), "{}", brief(&b));
    aa(&room, two());
    let b = step(
        &room,
        "Bb",
        &["Bb.Two"],
        vec![("Aa", two()), ("Bb", bb())],
        &["Aa"],
    );
    assert!(b.accepted(), "{}", brief(&b));
    let gone = "with no usable checked file";
    refused("rests-3", &room, vec![("Bb", bb())], &["Bb"], gone);
}

/// WHAT STILL RESTS ON ONE SNAPSHOT, kept as a test so that nobody need argue it: not whether an item is well typed, but that what a check is
/// handed is of one state of the sources. Two whole lower outputs of two states of `Aa` that share nothing in which they differ. No test can tell:
