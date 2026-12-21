// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a host gives antt only to have it back. Its own name for a refusal of its own comes back on the report's error ([`Refusal::with`]). And the modules
//! that its import lines name are listed among those that the reading of names led to ([`crate::session::ModuleReport::walked`]). Beside these: what it is told of the modules that a
//! header's `use` paths begin with, and the makers of what it hands over.

use super::nm;
use crate::build::{Level, Lhs, Node};
use crate::elab::error::ElabError;
use crate::fmt::FmtScope;
use crate::plugin::{
    Bracket, BuiltImport, BuiltModule, BuiltUse, Filling, LexScope, Opening, Plugin, PluginModule,
    Plugins, Refusal, Scope, StatedAt, Stretch, WithPlugins,
};
use crate::scope::{Led, ScopeErrorKind, Walked};
use crate::session::entry::{
    Declared, DeclaredKind, Entry, GuestScope, GuestUse, ImportLine, UseLine,
};
use crate::session::{
    CheckOptions, Child, DeclReport, LibraryChecked, MemoryModules, Status, check_modules,
};
use crate::span::{Handle, Span};
use std::sync::Arc;

const STOPS: Handle = Handle(70);
const REFUSES: Handle = Handle(71);
const BEGUN: Handle = Handle(72);
const PASSES_ON: Handle = Handle(73);
const NOT_CHECKED: Handle = Handle(74);
const BUILDS: Handle = Handle(80);
const OUTSIDE: Handle = Handle(81);
const ENDS: Handle = Handle(90);
const BEFORE: Handle = Handle(91);
/// a place outside every text of these tests
const FAR: Span = Span {
    start: 100_000,
    end: 100_001,
};

/// A host with one module that it fills, `Host.M`, from a text of its own, line by line. `x` is a name, which the line declares.
/// - `good x`: `x : Type 1`, `x = Type 0`.
/// - `refuse x`, `refuse-begun x`: the host refuses the group itself. `passes-on x TERM`: it has antt read the term, and hands antt's refusal on. `not-checked x`: a refusal of
///   the kind of which antt makes a note. `plain x`: the host refuses the group and gives no handle. `refuse-far x`: it refuses the group at a place outside its text.
/// - `reads TERM`: it has antt read the term, under a `use` leaf for `Host.Dep` that stands at the word `reads`, and drops the node.
/// - `ahead x TERM`: an abstract `x : Type 1`, `x = TERM`, submitted ahead. The one before it is lent to the term as `u`.
/// - `stop`: `fill` returns a refusal. `stop-far`: one at a place outside its text.
///
/// The module exports the syntax `⟦◌⟧`. A body `no` is refused where it stands, a body `outside` at the text's first byte, and any other is an antt term. The host does not
/// say where a use ends whose body begins with `!`, and refuses that of one which begins with `<` at the text's first byte.
struct Host {
    text: String,
    /// it states `Host.Dep` as an import, at these bytes of its text
    states: Option<std::ops::Range<u32>>,
}

impl Host {
    fn of(text: &str) -> Host {
        Host {
            text: text.to_string(),
            states: None,
        }
    }
}

impl Plugin for Host {
    fn root(&self) -> &str {
        "Host"
    }
    fn describe(&self) -> String {
        "a host that names its refusals".into()
    }
    fn children(&self, name: &str) -> Option<Vec<Child>> {
        Some(Child::among(["Host.M", "Host.Dep"], name))
    }
    fn module(&self, name: &str) -> Result<PluginModule, String> {
        let states = |bytes: &std::ops::Range<u32>| {
            let (stretch, bytes) = (0, bytes.clone());
            BuiltImport::new("Host.Dep", StatedAt::Written { stretch, bytes })
        };
        match name {
            "Host.M" => Ok(PluginModule::new(
                Some(BuiltModule {
                    stretches: vec![Stretch::at_the_margin(self.text.clone(), Handle(0))],
                    imports: self.states.iter().map(states).collect(),
                    uses: Vec::new(),
                    ..BuiltModule::default()
                }),
                vec!["⟦◌⟧".into()],
                "",
            )),
            // (a text, which the resolver behind the plug-in has)
            "Host.Dep" => Ok(PluginModule::new(None, Vec::new(), "")),
            _ => Err(format!("the host has no module `{name}`")),
        }
    }
    fn extent(&self, at: &Opening<'_>, cx: &mut LexScope<'_>) -> Result<usize, Refusal> {
        let first = Span::new(at.from, at.from + 1);
        match first.text(cx.text()) {
            "!" => Err(Refusal::new(first, "the host cannot say where this ends").with(ENDS)),
            "<" => Err(Refusal::new(Span::new(0, 1), "the host looks back").with(BEFORE)),
            _ => cx.pair(),
        }
    }
    fn build(&self, at: &Bracket<'_>, cx: &mut Scope<'_, '_, '_>) -> Result<Node, Refusal> {
        match at.text() {
            "no" => Err(Refusal::new(at.body, "the host refuses `no`").with(BUILDS)),
            "outside" => Err(Refusal::new(Span::new(0, 1), "the host looks about").with(OUTSIDE)),
            _ => cx.term(at.body),
        }
    }
    fn format(&self, at: &Bracket<'_>, _: &mut FmtScope<'_>) -> Result<String, Refusal> {
        Ok(at.text().into())
    }
    fn fill<'t>(
        &self,
        _: &str,
        mut m: Filling<'_, 't>,
        mut names: crate::names::NameTable<'_, 't>,
    ) -> Result<(), Refusal> {
        let (mut next, mut last) = (0, None);
        for line in m.written(0).split_inclusive('\n') {
            let from = next;
            next += line.len();
            let (word, rest) = line
                .trim_end()
                .split_once(' ')
                .unwrap_or((line.trim_end(), ""));
            let word_at = Span::new(from, from + word.len());
            match word {
                "stop" => return Err(Refusal::new(word_at, "the host stops here").with(STOPS)),
                "stop-far" => return Err(Refusal::new(FAR, "the host stops far off").with(STOPS)),
                "reads" => {
                    let scope = GuestScope {
                        uses: vec![GuestUse {
                            places: vec![word_at; 2],
                            ..super::leaves(&["Host.Dep"]).remove(0)
                        }],
                        ..GuestScope::default()
                    };
                    let term = Span::new(from + "reads ".len(), from + line.trim_end().len());
                    let mut g = m.builder().group(&[], &[]);
                    let _dropped = m.term(&mut names, &mut g, term, &scope)?;
                    continue;
                }
                _ => {}
            }
            let (name, term) = rest.split_once(' ').unwrap_or((rest, ""));
            let name_at = Span::new(from + word.len() + 1, from + word.len() + 1 + name.len());
            let f = names.name(&nm(name), name_at)?;
            let mut g = m.builder().group(&[], &[]);
            let refusal = match word {
                "good" => {
                    let ty = g.universe(Level::num(1), name_at);
                    let body = g.universe(Level::num(0), name_at);
                    g.clause(Lhs::Alias, body, Vec::new(), name_at);
                    m.submit(&names, &g.function(f, ty).expect("closes"));
                    continue;
                }
                "ahead" => {
                    let lend = |it| crate::scope::Import::lent(&nm("u"), it, None);
                    let scope = GuestScope {
                        globals: Vec::from_iter(last.map(lend)),
                        ..GuestScope::default()
                    };
                    let begins = name_at.end as usize + 1;
                    let at = Span::new(begins, begins + term.len());
                    let ty = g.universe(Level::num(1), name_at);
                    let body = m.term(&mut names, &mut g, at, &scope)?;
                    g.clause(Lhs::Alias, body, Vec::new(), name_at);
                    g.set_abstract();
                    let built = g.function(f, ty).expect("closes");
                    last = Some(m.submit_ahead(&names, &built).minted[0].1);
                    continue;
                }
                "refuse" => Refusal::new(name_at, "the host refuses this").with(REFUSES),
                "refuse-begun" => Refusal::new(name_at, "the host refuses this").with(BEGUN),
                "plain" => Refusal::new(name_at, "the host refuses this"),
                "refuse-far" => Refusal::new(FAR, "the host refuses this").with(REFUSES),
                "not-checked" => Refusal {
                    kind: ScopeErrorKind::NotChecked,
                    ..Refusal::new(name_at, "the host has not looked at this")
                }
                .with(NOT_CHECKED),
                "passes-on" => {
                    let at = Span::new(
                        name_at.end as usize + 1,
                        name_at.end as usize + 1 + term.len(),
                    );
                    let refused = m.term(&mut names, &mut g, at, &GuestScope::default());
                    refused
                        .expect_err("the test's term is refused")
                        .with(PASSES_ON)
                }
                _ => panic!("the host does not know the word `{word}`"),
            };
            let declared = [Declared {
                name: f,
                kind: DeclaredKind::Def,
                private: false,
                fixity: None,
            }];
            match word {
                "refuse-begun" => m.submit_refused_group(&names, &g, &declared, refusal.into()),
                _ => m.submit_refused(&names, &declared, refusal.into()),
            };
        }
        Ok(())
    }
}

const DEP: &str = "pub d : Type 1\nd = Type 0\n";

fn resolver(host: Host, lib: &str) -> WithPlugins<'static> {
    let plugins = Plugins::new(vec![Arc::new(host) as Arc<dyn Plugin>]).expect("one");
    let files = [("Lib", lib), ("Host.Dep", DEP)].map(|(n, s)| (n.to_string(), s.to_string()));
    WithPlugins::new(
        Box::new(MemoryModules(files.into_iter().collect())),
        plugins,
    )
    .expect("each root is a library")
}

/// `Host.M`, filled from `text`, and `Lib`, whose text is `lib`, checked with no cache.
fn checked(text: &str, lib: &str) -> LibraryChecked {
    let (text, lib) = (text.to_string(), lib.to_string());
    antt_terms::with_large_stack(move |stack| {
        let roots = ["Host.M", "Lib"].map(str::to_string);
        let mut resolve = resolver(Host::of(&text), &lib);
        check_modules(&roots, &mut resolve, CheckOptions::on(stack)).expect("it opens")
    })
}

#[test]
fn a_promised_item_is_shown_by_the_name_under_which_it_is_lent() {
    use crate::session::ahead::{HELPERS, TAKEN};
    for helpers in [None, Some(0)] {
        let (said, taken) = antt_terms::with_large_stack(move |stack| {
            HELPERS.set(helpers);
            let text = "ahead p Type 0\nahead a let y : u = Type 0 in Type 0\n";
            let mut resolve = resolver(Host::of(text), "");
            let roots = ["Host.M".to_string()];
            let c = check_modules(&roots, &mut resolve, CheckOptions::on(stack)).expect("it opens");
            let said = declared(&c, "Host.M", "a").errors[0].words();
            (said.into_owned(), TAKEN.get())
        });
        assert!(said.starts_with("expected type `u`"), "{said}");
        assert_eq!(taken[0], if helpers.is_some() { 2 } else { 0 });
    }
}

fn declared<'c>(c: &'c LibraryChecked, module: &str, name: &str) -> &'c DeclReport {
    let m = c.module(module).expect("reported");
    m.decls.iter().find(|d| d.name == name).expect("declared")
}

/// The one error of the declaration `name` of `module`.
fn refusal_of<'c>(c: &'c LibraryChecked, module: &str, name: &str) -> &'c ElabError {
    let d = declared(c, module, name);
    let [e] = &d.errors[..] else {
        panic!("{name}: {:?}", d.errors)
    };
    assert_eq!(d.status, Status::Rejected, "{name}");
    e
}

fn stopped<'c>(c: &'c LibraryChecked, module: &str) -> &'c ElabError {
    let m = c.module(module).expect("reported");
    m.stopped.as_ref().expect("it stopped")
}

// ------------------------------------------------------------------------------- a refusal's handle

/// The refusal that [`Plugin::fill`] returns stops the module, and what stopped it has the handle.
#[test]
fn what_stops_a_fill_comes_back_with_the_hosts_handle() {
    let c = checked("good a\nstop\ngood b\n", "");
    let e = stopped(&c, "Host.M");
    assert_eq!(
        (e.hosts(), &*e.words()),
        (Some(STOPS), "the host stops here")
    );
    assert_eq!(e.span.text("good a\nstop\n"), "stop");
}

/// A group that the host refuses itself is reported with the host's refusal, by either call. So is one for which it hands on a refusal of antt's own, under a handle of its own. A
/// refusal that was given no handle has none.
#[test]
fn a_group_that_the_host_refuses_is_reported_with_the_hosts_handle() {
    let text = "refuse a\nrefuse-begun b\npasses-on c (Type 0\nplain d\ngood e\n";
    let c = checked(text, "");
    let told = |name: &str| {
        let e = refusal_of(&c, "Host.M", name);
        (e.hosts(), e.words().into_owned())
    };
    let hosts = "the host refuses this".to_string();
    assert_eq!(told("a"), (Some(REFUSES), hosts.clone()));
    assert_eq!(told("b"), (Some(BEGUN), hosts.clone()));
    assert_eq!(told("d"), (None, hosts));
    let (handle, words) = told("c");
    assert_eq!(handle, Some(PASSES_ON));
    assert!(
        words.starts_with("the `(` at 3:13 is never closed"),
        "{words}"
    );
    assert_eq!(declared(&c, "Host.M", "e").status, Status::Admitted);
    // and but for the handle the two are one refusal: antt does not go by it
    let (with, without) = (refusal_of(&c, "Host.M", "a"), refusal_of(&c, "Host.M", "d"));
    assert_eq!(with.message, without.message);
}

/// A refusal at a place outside the text is moved to the text's start. The place is then antt's, and the refusal is still the host's.
#[test]
fn a_refusal_whose_place_is_moved_keeps_its_handle() {
    let c = checked("refuse-far a\ngood b\n", "");
    let e = refusal_of(&c, "Host.M", "a");
    assert_eq!((e.hosts(), e.span.start), (Some(REFUSES), 0));
    let c = checked("good a\nstop-far\n", "");
    let e = stopped(&c, "Host.M");
    assert_eq!(
        (e.hosts(), &*e.words(), e.span.start),
        (Some(STOPS), "the host stops far off", 0)
    );
}

/// Whoever imports a module that its host stopped is refused by antt, which quotes the host's words. That refusal is antt's own, and has no handle.
#[test]
fn the_refusal_of_an_importer_is_not_the_hosts() {
    let c = checked(
        "good a\nstop\n",
        "from Host.M use a\n\nabbrev y : Type 1\ny = a\n",
    );
    assert_eq!(stopped(&c, "Host.M").hosts(), Some(STOPS));
    let e = stopped(&c, "Lib");
    let words = e.words();
    assert!(words.contains("the host stops here"), "{words}");
    assert_eq!(e.hosts(), None);
    // (It holds where the stop began as data, and there the host's own refusal has its handle.)
    let [crate::message::Part::ImportRefused(refused)] = e.message.found() else {
        panic!("one part: {:?}", e.message)
    };
    let crate::message::WhyNot::Stopped { bottom, .. } = &refused.why else {
        panic!("a stopped import: {refused:?}")
    };
    assert_eq!(
        (bottom.module(), bottom.error().hosts()),
        ("Host.M", Some(STOPS))
    );
}

/// The refusal that [`Plugin::build`] returns for a use of its syntax in a file's text.
#[test]
fn a_use_of_syntax_that_the_host_refuses_is_reported_with_the_hosts_handle() {
    let lib = "from Host.M use syntax ⟦◌⟧\n\nabbrev y : Type 1\ny = ⟦no⟧\n\nabbrev z : Type 1\nz = ⟦Type 0⟧\n";
    let c = checked("", lib);
    let e = refusal_of(&c, "Lib", "y");
    assert_eq!(
        (e.hosts(), &*e.words()),
        (Some(BUILDS), "the host refuses `no`")
    );
    assert_eq!(e.span.text(lib), "no");
    assert_eq!(declared(&c, "Lib", "z").status, Status::Admitted);
}

/// A word in the body of a bracket is one that the text spells, so no `use` line is supposed for it: the line could change how the body is read.
#[test]
fn no_use_line_is_supposed_for_a_word_in_a_bracket() {
    for (bound, shown) in [("e", "`d`"), ("d", "`Host.Dep.d`")] {
        let lib = format!(
            "from Host.M use syntax ⟦◌⟧\n\ny : Id (Type 1) Host.Dep.d (Type 0)\ny = refl\n\nz : Type 1\nz = ⟦({bound} : Type 0) → Type 0⟧\n"
        );
        let c = checked("", &lib);
        let words = refusal_of(&c, "Lib", "y").words();
        assert!(words.contains(shown), "{words}");
    }
}

/// The refusal that [`Plugin::extent`] returns, which the lexer makes an error of the text.
#[test]
fn a_use_whose_end_the_host_does_not_say_is_reported_with_the_hosts_handle() {
    let lib = "from Host.M use syntax ⟦◌⟧\n\nabbrev y : Type 1\ny = ⟦!⟧\n";
    let c = checked("", lib);
    let e = stopped(&c, "Lib");
    assert_eq!(
        (e.hosts(), &*e.words(), e.span.text(lib)),
        (Some(ENDS), "the host cannot say where this ends", "!")
    );
}

/// Where antt says something else in the place of the host's message, there is no handle: the words are antt's, and the host's name for its own refusal is no name for them.
/// antt blames the plug-in for a refusal at a place that it was not shown, and quotes its words; it tells of the `<-` of a `do` statement; and it makes a note.
#[test]
fn what_antt_says_in_the_hosts_place_has_no_handle() {
    let header = "from Host.M use syntax ⟦◌⟧\n\nabbrev y : Type 1\n";
    let c = checked("", &format!("{header}y = ⟦outside⟧\n"));
    let e = refusal_of(&c, "Lib", "y");
    let words = e.words();
