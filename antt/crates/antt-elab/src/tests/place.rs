



















                        fixity: None,
                        kind: DeclaredKind::Def,
                        name: f,
                        private: false,
                    crate::span::Handle(0),
                    g.clause(Lhs::Alias, term, Vec::new(), names.span(f));
                    let declared = Declared {
                    m.submit(&names, &g.function(f, ty).expect("closes"));
                    m.submit_refused(&names, &[declared], refusal.into());
                    self.refused.borrow_mut().push(refusal.clone());
                    self.text.clone(),
                    };
                &mut g,
                &mut names,
                &scope,
                )],
                ..BuiltModule::default()
                .expect("a term in braces");
                .ok_or_else(|| Refusal::new(at.whole, "no such variable")),
                .strip_suffix(" }")
                .trim_end()
                continue;
                Err(refusal) => {
                format!("{line}:{column}")
                imports: Vec::new(),
                Ok(term) => {
                Part::Place(place).print().into_text(),
                Span::new(ty_at, ty_at + ty.len()),
                stretches: vec![crate::plugin::Stretch::at_the_margin(
                uses: Vec::new(),
                }
                }
            " (note: the `;` at 1:23 is the record's: ",
            " under the header at 2:3 as a member would be, ",
            "(",
            "(",
            ", but the `[` opened at 1:10 is still open; indent it past column 1 ",
            ";",
            "[",
            "`⟦` already opens the syntax imported at 1:19; import this one ",
            "expected `)` to close the `(` at 1:3, found ",
            "f (s as) = as",
            "f = (a b",
            "f = g (h [ z ↦ k\n) ]",
            "f = record { x = do a ; b ; y = c }",
            "from M use syntax ⟦◌⟧\nfrom N use syntax ⟦◌⟧\n",
            "from Toy.M use good, syntax ⟦◌⟧\n\nabbrev pub f : good → Type 2 → Type 1 → Type 2\nf x a_b = λ x. ⟦ local {name} ⟧\n"
            "mod _ (B : T) where\n  mod _ (A : T)\n    k : A\n",
            "mod",
            "the `(` at 1:5 is never closed (reached end of file)",
            "⟦◌⟧",
            );
            )?;
            .expect("each root is a library");
            .expect("opens");
            .filter(|part| !matches!(part, Part::Place(_)))
            .find(|part| write_out_a_place(&part.print()));
            _ => None,
            assert!(at.holds_in(text), "{at:?} is no range of the text");
            assert_eq!(
            at.text(text)
            built: Some(BuiltModule {
            identity: String::new(),
            keeps_its_imports: false,
            let (line, column) = lines.line_col(text, at.start);
            let (ty, rest) = rest.split_once(" } = { ").expect("a type, then a term");
            let at = place.at();
            let f = names.name(&nm(name), Span::new(name_at, name_at + name.len()))?;
            let mut g = m.builder().group(&[], &[]);
            let name_at = line_at;
            let Some((name, rest)) = line.split_once(" : { ") else {
            let term = rest
            let term_at = Span::new(term_at, term_at + term.len());
            let term_at = ty_at + ty.len() + " } = { ".len();
            let ty = m.term(
            let ty_at = name_at + name.len() + " : { ".len();
            line_at += line.len();
            match m.term(&mut names, &mut g, term_at, &scope) {
            None => cx.term(at.body),
            Part::Place(place) => Some(*place),
            Part::Place(place).print().into_text(),
            place.at().start as usize,
            refused: Default::default(),
            return Err(format!("the toy has no module `{name}`"));
            reused,
            Some("before") => cx.local(&nm("x"), Span::new(0, 3)).map(|_| unreachable!()),
            Some(name) => (cx.local(&nm(name), at.body)?)
            syntax: vec!["⟦◌⟧".into()],
            text,
            }
            }),
            };
        "a toy that reads lines".into()
        "Toy"
        "{words}"
        "{words}"
        &self,
        (
        (
        (
        (
        (
        (
        (
        ("f = λ_. t", " (note: at 1:5, `λ_` is one name; ", "λ_"),
        (at + above.len(), "4:22".to_string(), true)
        (c, toy.refused.take())
        (f.status, f.errors.first().map(|e| e.words().into_owned()))
        (m.stopped.as_ref().expect("stopped"), &*m.src)
        )
        )
        ),
        ),
        ),
        ),
        ),
        ),
        ..CheckOptions::on(stack)
        .any(|w| w[0].is_ascii_digit() && w[1] == b':' && w[2].is_ascii_digit())
        .chain(message.advice().unwrap_or_default())
        .collect()
        .collect()
        .collect();
        .filter_map(|part| match part {
        .iter()
        .map(|(name, text)| (name.to_string(), text.to_string()))
        .map(|place| {
        _: &str,
        assert!(words.contains(says), "{src}: {words}");
        assert_eq!(read_in(&bad.errors[0].message, src), ["("]);
        assert_eq!(read_in(&e.message, src), [at], "{src}: {words}");
        assert_eq!(src, text);
        assert_eq!(written_out, None, "{src}");
        cache: cache.map(|dir| Cache { dir, threads: 0 }),
        check_modules(&roots, &mut MemoryModules(files), options(stack, None)).expect("opens")
        Err(e) => e,
        Err(Refusal::new(at.whole, "the toy formats nothing"))
        for line in m.written(0).split_inclusive('\n') {
        format!(
        if name != "Toy.M" {
        let (bad, src) = declared(&c, "Toy.M", "bad");
        let (c, _) = filled(GOOD_AND_BAD, &lib(name), None);
        let (c, _) = filled(text, LIB, Some(&dir));
        let (f, _) = declared(&c, "Lib", "f");
        let body = at.body.text(at.written).trim();
        let c = check_modules(&["Lib".to_string()], &mut resolve, options(stack, cache))
        let e = syntax_error(src);
        let files = [("Lib".to_string(), lib)].into_iter().collect();
        let m = c.module(name).expect("reported");
        let mut line_at = 0;
        let mut resolve = WithPlugins::new(Box::new(MemoryModules(files)), plugins)
        let place = places(&bad.errors[0].message)[0];
        let plugins = Plugins::new(vec![Arc::clone(&toy) as Arc<dyn Plugin>]).expect("one");
        let reused = declared(&c, "Toy.M", "good").0.reused;
        let roots = ["Top".to_string()];
        let scope = GuestScope::default();
        let toy = Arc::new(Lines {
        let words = e.message.to_string();
        let written_out = (e.message.found().iter())
        match body.strip_prefix("local ") {
        mut m: Filling<'_, 't>,
        mut names: crate::names::NameTable<'_, 't>,
        Ok(())
        Ok(_) => panic!("it parses: {src}"),
        Ok(PluginModule {
        panic!("{refused:?}")
        run(&format!("{above}{GOOD_AND_BAD}")),
        Some(crate::session::Child::among(["Toy.M"], name))
        words.contains("`Bad`") && words.contains("the `(` at 4:5 is never closed"),
        words.starts_with("the `(` at 3:22 is never closed"),
        }
        }
        }
        })
        })
        })
        });
    (d, &m.src)
    (message.found().iter())
    (places(message).into_iter())
    (words.as_bytes().windows(3))
    ) -> Result<(), Refusal> {
    );
    );
    );
    /// what [`Filling::term`] refused
    ] {
    antt_terms::with_large_stack(move |stack| {
    assert!(
    assert!(
    assert!(elsewhere.is_some_and(|said| said.contains("outside")));
    assert!(nearest.is_some_and(|said| said.contains("Type 1")));
    assert!(no_variable.is_some_and(|said| said.contains("no such variable")));
    assert_eq!(
    assert_eq!((bad.status, src), (Status::Rejected, text.as_str()));
    assert_eq!((read_in(&e.message, text), text), (vec!["("], bad));
    assert_eq!((spelled.as_str(), reused), ("2:22", false));
    assert_eq!((y.status, src), (Status::Rejected, lib));
    assert_eq!(places(&e.message), []);
    assert_eq!(read_in(&bad.errors[0].message, src), ["("]);
    assert_eq!(read_in(&refusal.message, &text), ["("]);
    assert_eq!(read_in(&stopped.message, &m.src), ["("]);
    assert_eq!(read_in(&y.errors[0].message, src), ["("]);
    assert_eq!(status("a_b"), (Status::Admitted, None));
    Bracket, BuiltModule, Filling, Plugin, PluginModule, Plugins, Refusal, Scope, WithPlugins,
    Cache, CheckOptions, DeclReport, LibraryChecked, MemoryModules, Status, check_modules,
    cache: Option<&std::path::Path>,
    CheckOptions {
    fn build(&self, at: &Bracket<'_>, cx: &mut Scope<'_, '_, '_>) -> Result<Node, Refusal> {
    fn children(&self, name: &str) -> Option<Vec<crate::session::Child>> {
    fn describe(&self) -> String {
    fn fill<'t>(
    fn format(&self, at: &Bracket<'_>, _: &mut FmtScope<'_>) -> Result<String, Refusal> {
    fn module(&self, name: &str) -> Result<PluginModule, String> {
    fn root(&self) -> &str {
    for (src, says, at) in [
    let (_, elsewhere) = status("before");
    let (_, nearest) = status("x");
    let (_, no_variable) = status("good");
    let (at, spelled, reused) = run(GOOD_AND_BAD);
    let (bad, src) = declared(&c, "Toy.M", "bad");
    let (c, _) = filled(GOOD_AND_BAD, lib, None);
    let (c, _) = filled(text, LIB, None);
    let (c, refused) = filled(&text, LIB, None);
    let (e, _) = stopped("Top");
    let (e, text) = stopped("Bad");
    let (text, lib) = (text.to_string(), lib.to_string());
    let (y, src) = declared(&c, "Lib", "y");
    let [refusal] = &refused[..] else {
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let above = "two lines\nput in above\n";
    let bad = "\n\npub x : Type 1\nx = (Type 0\n";
    let c = antt_terms::with_large_stack(move |stack| {
    let cache = cache.map(std::path::Path::to_path_buf);
    let d = m.decls.iter().find(|d| d.name == name).expect("declared");
    let dir = std::env::temp_dir().join(format!("antt-place-moved-{}", std::process::id()));
    let files = [("Bad", bad), ("Top", "from Bad use x\n")]
    let lib = "from Toy.M use syntax ⟦◌⟧\n\nabbrev pub y : Type 1\ny = ⟦ (Type 0 ⟧\n";
    let lib = |name: &str| {
    let lines = LineMap::new(text);
    let m = c.module("Toy.M").expect("reported");
    let m = c.module(module).expect("reported");
    let run = |text: &str| {
    let status = |name| {
    let stopped = m.stopped.as_ref().expect("stopped");
    let stopped = |name: &str| {
    let text = "\nworse : { (Type 1 } = { Type 0 }\n";
    let text = format!("a line of the front end's own\n{GOOD_AND_BAD}");
    let words = bad.errors[0].words();
    let words = e.words();
    lib: &str,
    match crate::parse_file(src, StackBudget::UNLIMITED) {
    refused: crate::tests::cells::RefCell<Vec<Refusal>>,
    text: &str,
    text: String,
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
    });
    };
    };
    };
    };
    };
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[track_caller]
) -> (LibraryChecked, Vec<Refusal>) {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A place that an error's words name is a part of them ([`Part::Place`]), with its range in the text.
/// `name : { type } = { term }` of the text declares a name, and antt reads the type and the term where
/// A plug-in takes a variable of the text by its name: the nearest, also one that the text must escape; and nothing else that the name may mean.
/// A plug-in with one module, `Toy.M`, which it fills from a text of its own. A line
/// A refusal that the plug-in returns from [`Plugin::fill`] stops the module.
/// A term in a use of the plug-in's syntax, which the plug-in has antt read ([`Scope::term`]), stands in
/// An importer's report quotes the error that stopped the import. The place in the quotation lies in
/// antt's refusal of a term goes to the plug-in, which hands it back for the module's report.
/// are put in above two groups: one is installed from its record, and the other has the error.
/// directory `cache` if one is given; and what [`Filling::term`] refused.
/// exports the syntax `⟦◌⟧`, whose body is an antt term.
/// No record in the cache holds an error, so an error's words are made anew in each run. Here lines
/// that antt prints it as the line and column where that range starts.
/// the import's text, so the quotation spells it out in words and holds no `Place` part.
/// The module `Lib`, whose text is `lib`, checked with `Toy.M` filled from `text`, over the cache
/// The places among the parts of `message`.
/// The report of `name` in `module`, and the module's text.
/// the text of the module that uses the syntax.
/// they stand. Any other line is skipped. A type that antt refuses stops the module. The module
/// What stands in `text` at each place of `message`. Asserts that each place is a range of `text`, and
/// Whether `words` write out a line and a column, as `3:5`.
const GOOD_AND_BAD: &str = "good : { Type 1 } = { Type 0 }\nbad : { Type 1 } = { (Type 0 }\n";
const LIB: &str = "from Toy.M use good\n\nabbrev pub x : Type 1\nx = good\n";
fn a_place_goes_through_a_plugin_as_a_range_of_the_text_that_it_fills_from() {
fn a_place_goes_through_a_plugin_that_stops_its_module() {
fn a_place_in_a_use_of_syntax_is_a_range_of_the_text_that_the_use_stands_in() {
fn a_place_is_a_range_of_the_text_of_the_module_whose_report_holds_the_error() {
fn a_plugin_takes_a_variable_by_its_name() {
fn after_a_group_has_moved_its_errors_places_are_ranges_of_the_new_text() {
fn declared<'c>(c: &'c LibraryChecked, module: &str, name: &str) -> (&'c DeclReport, &'c str) {
fn filled(
fn options(stack: StackBudget, cache: Option<std::path::PathBuf>) -> CheckOptions {
fn places(message: &Message) -> Vec<Place> {
fn read_in<'t>(message: &Message, text: &'t str) -> Vec<&'t str> {
fn syntax_error(src: &str) -> crate::error::SyntaxError {
fn the_lexer_the_layout_pass_and_the_parser_name_a_place_by_a_part() {
fn write_out_a_place(words: &str) -> bool {
impl Plugin for Lines {
struct Lines {
use antt_terms::StackBudget;
use crate::build::{Lhs, Node};
use crate::fmt::FmtScope;
use crate::message::{Message, Part, Place};
use crate::plugin::{
use crate::session::entry::{Declared, DeclaredKind, GuestScope};
use crate::session::{
use crate::span::{LineMap, Span};
use std::sync::Arc;
use super::nm;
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
