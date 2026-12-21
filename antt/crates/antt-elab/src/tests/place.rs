// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A place that an error's words name is a part of them ([`Part::Place`]), with its range in the text.

use super::nm;
use crate::build::{Lhs, Node};
use crate::fmt::FmtScope;
use crate::message::{Message, Part, Place};
use crate::plugin::{
    Bracket, BuiltModule, Filling, Plugin, PluginModule, Plugins, Refusal, Scope, WithPlugins,
};
use crate::session::entry::{Declared, DeclaredKind, GuestScope};
use crate::session::{
    Cache, CheckOptions, DeclReport, LibraryChecked, MemoryModules, Status, check_modules,
};
use crate::span::{LineMap, Span};
use antt_terms::StackBudget;
use std::sync::Arc;

/// The places among the parts of `message`.
fn places(message: &Message) -> Vec<Place> {
    (message.found().iter())
        .chain(message.advice().unwrap_or_default())
        .filter_map(|part| match part {
            Part::Place(place) => Some(*place),
            _ => None,
        })
        .collect()
}

/// What stands in `text` at each place of `message`. Asserts that each place is a range of `text`, and
/// that antt prints it as the line and column where that range starts.
#[track_caller]
fn read_in<'t>(message: &Message, text: &'t str) -> Vec<&'t str> {
    let lines = LineMap::new(text);
    (places(message).into_iter())
        .map(|place| {
            let at = place.at();
            assert!(at.holds_in(text), "{at:?} is no range of the text");
            let (line, column) = lines.line_col(text, at.start);
            assert_eq!(
                Part::Place(place).print().into_text(),
                format!("{line}:{column}")
            );
            at.text(text)
        })
        .collect()
}

/// Whether `words` write out a line and a column, as `3:5`.
fn write_out_a_place(words: &str) -> bool {
    (words.as_bytes().windows(3))
        .any(|w| w[0].is_ascii_digit() && w[1] == b':' && w[2].is_ascii_digit())
}

fn syntax_error(src: &str) -> crate::error::SyntaxError {
    match crate::parse_file(src, StackBudget::UNLIMITED) {
        Ok(_) => panic!("it parses: {src}"),
        Err(e) => e,
    }
}

#[test]
fn the_lexer_the_layout_pass_and_the_parser_name_a_place_by_a_part() {
    for (src, says, at) in [
        (
            "f = (a b",
            "the `(` at 1:5 is never closed (reached end of file)",
            "(",
        ),
        (
            "f (s as) = as",
            "expected `)` to close the `(` at 1:3, found ",
            "(",
        ),
        (
            "f = record { x = do a ; b ; y = c }",
            " (note: the `;` at 1:23 is the record's: ",
            ";",
        ),
        (
            "f = g (h [ z ↦ k\n) ]",
            ", but the `[` opened at 1:10 is still open; indent it past column 1 ",
            "[",
        ),
        (
            "mod _ (B : T) where\n  mod _ (A : T)\n    k : A\n",
            " under the header at 2:3 as a member would be, ",
            "mod",
        ),
        (
            "from M use syntax ⟦◌⟧\nfrom N use syntax ⟦◌⟧\n",
            "`⟦` already opens the syntax imported at 1:19; import this one ",
            "⟦◌⟧",
        ),
        ("f = λ_. t", " (note: at 1:5, `λ_` is one name; ", "λ_"),
    ] {
        let e = syntax_error(src);
        let words = e.message.to_string();
        assert!(words.contains(says), "{src}: {words}");
        assert_eq!(read_in(&e.message, src), [at], "{src}: {words}");
        let written_out = (e.message.found().iter())
            .filter(|part| !matches!(part, Part::Place(_)))
            .find(|part| write_out_a_place(&part.print()));
        assert_eq!(written_out, None, "{src}");
    }
}

fn options(stack: StackBudget, cache: Option<std::path::PathBuf>) -> CheckOptions {
    CheckOptions {
        cache: cache.map(|dir| Cache { dir, threads: 0 }),
        ..CheckOptions::on(stack)
    }
}

/// An importer's report quotes the error that stopped the import. The place in the quotation lies in
/// the import's text, so the quotation spells it out in words and holds no `Place` part.
#[test]
fn a_place_is_a_range_of_the_text_of_the_module_whose_report_holds_the_error() {
    let bad = "\n\npub x : Type 1\nx = (Type 0\n";
    let files = [("Bad", bad), ("Top", "from Bad use x\n")]
        .iter()
        .map(|(name, text)| (name.to_string(), text.to_string()))
        .collect();
    let c = antt_terms::with_large_stack(move |stack| {
        let roots = ["Top".to_string()];
        check_modules(&roots, &mut MemoryModules(files), options(stack, None)).expect("opens")
    });
    let stopped = |name: &str| {
        let m = c.module(name).expect("reported");
        (m.stopped.as_ref().expect("stopped"), &*m.src)
    };
    let (e, text) = stopped("Bad");
    assert_eq!((read_in(&e.message, text), text), (vec!["("], bad));
    let (e, _) = stopped("Top");
    let words = e.words();
    assert!(
        words.contains("`Bad`") && words.contains("the `(` at 4:5 is never closed"),
        "{words}"
    );
    assert_eq!(places(&e.message), []);
}

/// A plug-in with one module, `Toy.M`, which it fills from a text of its own. A line
/// `name : { type } = { term }` of the text declares a name, and antt reads the type and the term where
/// they stand. Any other line is skipped. A type that antt refuses stops the module. The module
/// exports the syntax `⟦◌⟧`, whose body is an antt term.
struct Lines {
    text: String,
    /// what [`Filling::term`] refused
    refused: crate::tests::cells::RefCell<Vec<Refusal>>,
}

impl Plugin for Lines {
    fn root(&self) -> &str {
        "Toy"
    }
    fn describe(&self) -> String {
        "a toy that reads lines".into()
    }
    fn children(&self, name: &str) -> Option<Vec<crate::session::Child>> {
        Some(crate::session::Child::among(["Toy.M"], name))
    }
    fn module(&self, name: &str) -> Result<PluginModule, String> {
        if name != "Toy.M" {
            return Err(format!("the toy has no module `{name}`"));
        }
        Ok(PluginModule {
            built: Some(BuiltModule {
                stretches: vec![crate::plugin::Stretch::at_the_margin(
                    self.text.clone(),
                    crate::span::Handle(0),
                )],
                uses: Vec::new(),
                imports: Vec::new(),
                ..BuiltModule::default()
            }),
            syntax: vec!["⟦◌⟧".into()],
            identity: String::new(),
            keeps_its_imports: false,
        })
    }
    fn build(&self, at: &Bracket<'_>, cx: &mut Scope<'_, '_, '_>) -> Result<Node, Refusal> {
        let body = at.body.text(at.written).trim();
        match body.strip_prefix("local ") {
