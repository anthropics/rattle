// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Where a use of imported syntax ends (`crate::plugin::Plugin::extent`), and what is a comment of
//! antt's, with two guests that are not the toy of `super::plugin`.
//!
//! WORDS (root `Words`, `⟪◌⟫`): bare words and strings, `"…"`. A string may hold the closer, an odd bracket,
//! anything but a `"`. A use stands for the number of characters in its strings.
//!
//! TMPL (root `Tmpl`, `⟦◌⟧`): bare words and holes, `${ antt }`, each of which is handed back to antt in the
//! middle of the guest's own reading. A use stands for the sum of its holes.

use super::nm;
use crate::build::{Argument, Node};
use crate::error::SyntaxErrorKind;
use crate::fmt::{FmtScope, format_with};
use crate::hash::Map;
use crate::plugin::{
    Bracket, LexScope, Opening, Plugin, PluginModule, Plugins, Refusal, Scope, WithPlugins,
    comments, delimiters, uses_in_file, uses_in_file_with, uses_in_term,
};
use crate::session::{CheckOptions, Checked, Status, check_with};
use crate::span::Span;
use crate::token::{Guests, Tokens, Trivium, lex, lex_with};
use std::sync::Arc;

const NAT: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ninfixl 6 ◌+◌\nabbrev pub ◌+◌ : ℕ → ℕ → ℕ\nzero + n = n\nsuc m + n = suc (m + n)\n";

/// The texts of the two guests' modules, which the resolver behind them has.
pub(super) const TEXTS: [(&str, &str); 4] = [
    ("Words.Nat", NAT),
    ("Words.Say", "use Words.Nat\n"),
    ("Tmpl.Nat", NAT),
    ("Tmpl.Sum", "use Tmpl.Nat\n"),
];

/// A module that its plug-in does not build: its text is in [`TEXTS`].
fn module(syntax: &[&str]) -> Result<PluginModule, String> {
    Ok(PluginModule {
        built: None,
        syntax: syntax.iter().map(|s| s.to_string()).collect(),
        identity: String::new(),
        keeps_its_imports: false,
    })
}

/// `name` of `nat`, a copy of [`NAT`].
fn of_nat(cx: &mut Scope<'_, '_, '_>, nat: &str, name: &str, at: Span) -> Node {
    let found = cx.export(nat, &nm(name));
    match name {
        "◌+◌" => cx.group().global(found[0], at),
        _ => cx.group().constructor_ref(found, at),
    }
}

// --------------------------------------------------------------------------------------- Words

/// What the guest does wrong, for the tests of what antt holds a plug-in to.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
enum Fault {
    #[default]
    None,
    /// `extent` answers this many bytes before the right place (a negative number: after it)
    Off(isize),
    /// `extent` refuses at the text's first byte
    RefusesElsewhere,
    /// `extent` asks antt to read from the text's first byte
    AsksElsewhere,
}

#[derive(Default)]
struct Words(Fault);

/// The strings of Words' text `text` from byte `from` to the `close` that stands in none, and where that
/// stands.
fn strings(text: &str, from: usize, close: &str) -> Result<(Vec<Span>, usize), Refusal> {
    let (mut at, mut found) = (from, Vec::new());
    while at < text.len() {
        if text[at..].starts_with(close) {
            return Ok((found, at));
        }
        if text[at..].starts_with('"') {
            let Some(n) = text[at + 1..].find('"') else {
                return Err(Refusal::new(
                    Span::new(at, at + 1),
                    "this string is not closed",
                ));
            };
            found.push(Span::new(at + 1, at + 1 + n));
            at += n + 2;
        } else {
            at += text[at..].chars().next().map_or(1, char::len_utf8);
        }
    }
    Err(Refusal::new(Span::at(from), "these words are not closed"))
}

impl Plugin for Words {
    fn root(&self) -> &str {
        "Words"
    }
    fn describe(&self) -> String {
        "the words of antt's tests".into()
    }
    fn children(&self, name: &str) -> Option<Vec<crate::session::Child>> {
        Some(crate::session::Child::among(
            ["Words.Nat", "Words.Say"],
            name,
        ))
    }
    fn module(&self, name: &str) -> Result<PluginModule, String> {
        match name {
            "Words.Nat" => module(&[]),
            "Words.Say" => module(&["⟪◌⟫"]),
            _ => Err(format!("no module `{name}`")),
        }
    }
    fn extent(&self, at: &Opening<'_>, cx: &mut LexScope<'_>) -> Result<usize, Refusal> {
        let end = strings(cx.text(), at.from, at.close)?.1;
        match self.0 {
            Fault::Off(by) => Ok(end.wrapping_add_signed(-by)),
            Fault::RefusesElsewhere => Err(Refusal::new(Span::at(0), "no")),
            Fault::AsksElsewhere => {
                let refused = cx.antt(0, at.close);
                // (what the plug-in is handed says from where, as data)
                use crate::matter::{Matter, scope::Finding};
                let found = refused.as_ref().err().and_then(|r| r.message.matter());
                assert!(
                    matches!(found, Some(Matter::Scope(found))
                        if matches!(**found, Finding::AskedToReadFromNoPlaceInTheBody { from: 0 })),
                    "{refused:?}"
                );
                refused
            }
            _ => Ok(end),
        }
    }
    fn build(&self, at: &Bracket<'_>, cx: &mut Scope<'_, '_, '_>) -> Result<Node, Refusal> {
        let text = &at.src[..at.whole.end as usize];
        let (strings, end) = strings(text, at.body.start as usize, "⟫")?;
        assert_eq!(end, at.body.end as usize, "where `extent` said");
        let mut n = of_nat(cx, "Words.Nat", "zero", at.whole);
        for _ in strings.iter().flat_map(|s| s.text(at.src).chars()) {
            let suc = of_nat(cx, "Words.Nat", "suc", at.whole);
            n = cx.group().app(suc, Argument::Explicit(n), at.whole);
        }
        Ok(n)
    }
    fn format(&self, at: &Bracket<'_>, _: &mut FmtScope<'_>) -> Result<String, Refusal> {
        Ok(at.text().trim().to_string())
    }
}

// ---------------------------------------------------------------------------------------- Tmpl

struct Tmpl;

/// The holes of Tmpl's text `text` from byte `from` to the `close` that stands in none, and where that stands.
/// `antt` says where the antt text that begins at a byte ends.
fn holes(
    text: &str,
    from: usize,
    close: &str,
    antt: &mut dyn FnMut(usize) -> Result<usize, Refusal>,
) -> Result<(Vec<Span>, usize), Refusal> {
    let (mut at, mut found) = (from, Vec::new());
    while at < text.len() {
        if text[at..].starts_with(close) {
            return Ok((found, at));
        }
        if text[at..].starts_with("${") {
            let end = antt(at + 2)?;
            found.push(Span::new(at + 2, end));
            at = end + 1;
        } else {
            at += text[at..].chars().next().map_or(1, char::len_utf8);
        }
    }
    Err(Refusal::new(Span::at(from), "this template is not closed"))
}

impl Plugin for Tmpl {
    fn root(&self) -> &str {
        "Tmpl"
    }
    fn describe(&self) -> String {
        "the templates of antt's tests".into()
    }
    fn children(&self, name: &str) -> Option<Vec<crate::session::Child>> {
        Some(crate::session::Child::among(["Tmpl.Nat", "Tmpl.Sum"], name))
    }
    fn module(&self, name: &str) -> Result<PluginModule, String> {
        match name {
            "Tmpl.Nat" => module(&[]),
            "Tmpl.Sum" => module(&["⟦◌⟧"]),
            _ => Err(format!("no module `{name}`")),
        }
    }
    fn extent(&self, at: &Opening<'_>, cx: &mut LexScope<'_>) -> Result<usize, Refusal> {
        let antt = &mut |from| cx.antt(from, "}");
        Ok(holes(cx.text(), at.from, at.close, antt)?.1)
    }
    fn build(&self, at: &Bracket<'_>, cx: &mut Scope<'_, '_, '_>) -> Result<Node, Refusal> {
        let text = &at.src[..at.whole.end as usize];
        let antt = &mut |from| cx.antt(from, "}");
        let (holes, end) = holes(text, at.body.start as usize, "⟧", antt)?;
        assert_eq!(end, at.body.end as usize, "where `extent` said");
        let mut sum = of_nat(cx, "Tmpl.Nat", "zero", at.whole);
        for hole in holes {
            let term = cx.term(hole)?;
            let plus = of_nat(cx, "Tmpl.Nat", "◌+◌", at.whole);
            let half = cx.group().app(plus, Argument::Explicit(sum), at.whole);
            sum = cx.group().app(half, Argument::Explicit(term), at.whole);
        }
        Ok(sum)
    }
    /// The text as written, but for the holes, which antt lays out.
    fn format(&self, at: &Bracket<'_>, cx: &mut FmtScope<'_>) -> Result<String, Refusal> {
        let text = &at.src[..at.whole.end as usize];
        let antt = &mut |from| cx.antt(from, "}");
        let (holes, _) = holes(text, at.body.start as usize, "⟧", antt)?;
        let (mut out, mut from) = (String::new(), at.body.start as usize);
        for hole in holes {
            out += &at.written[from..hole.start as usize];
            let term = cx.term(hole, cx.place())?;
            // (the brace written after a `--` comment would be a part of it)
            let ends_in_a_comment = (comments(&term, Span::new(0, term.len())).last())
                .is_some_and(|c| c.end as usize == term.len() && c.text(&term).starts_with("--"));
            out += &format!(" {term}{}", if ends_in_a_comment { "\n" } else { " " });
            from = hole.end as usize;
        }
        Ok(out + &at.written[from..at.body.end as usize])
    }
}

// ------------------------------------------------------------------------------------- running

fn with_words(fault: Fault) -> Plugins {
    Plugins::new(vec![Arc::new(Words(fault)), Arc::new(Tmpl)]).expect("two roots")
}

pub(super) fn both() -> Plugins {
    with_words(Fault::None)
}

struct Ran {
    checked: Checked,
    values: Map<String, String>,
}

/// `entry` checked beside the library modules `files`.
fn run_among(
    plugins: impl FnOnce() -> Plugins + Send + 'static,
    files: &[(&str, &str)],
    entry: &str,
) -> Ran {
    let map: Map<String, String> = (files.iter())
        .map(|(n, s)| (n.to_string(), s.to_string()))
        .collect();
    let entry = entry.to_string();
    super::with_large_stack(move |stack| {
        let mut map = map;
        map.extend(TEXTS.map(|(name, text)| (name.to_string(), text.to_string())));
        // (with the texts of the toy of `super::plugin`, which some tests here run)
        let mut resolve = WithPlugins::new(super::plugin::behind(map), plugins())
            .expect("each root is a library");
        let checked = check_with(
            &entry,
            crate::session::TEXT_MODULE,
            &mut resolve,
            CheckOptions::on(stack),
        );
        let values = (checked.decls.iter())
            .filter(|d| d.status == Status::Admitted)
            .filter_map(|d| Some((d.name.clone(), checked.normal_form(&d.name).ok()?)))
            .collect();
        Ran { checked, values }
    })
}

const WORDS: &str = "from Words.Nat use ℕ\nfrom Words.Say use syntax ⟪◌⟫\n\n";
const TMPL: &str = "from Tmpl.Nat use suc, zero, ℕ\nfrom Tmpl.Sum use syntax ⟦◌⟧\n\nabbrev pub one : ℕ\none = suc zero\n\n";

/// The value of `a`, where the text after `head` is `a : ℕ`, `a = body`: how many `suc` it has.
#[track_caller]
fn value(head: &str, body: &str) -> usize {
    let ran = run_among(both, &[], &format!("{head}abbrev a : ℕ\na = {body}\n"));
    let stopped = &ran.checked.stopped;
    assert!(stopped.is_none(), "{body}: {stopped:?}");
    let a = ran.checked.decls.last().expect("a");
    assert_eq!(a.status, Status::Admitted, "{body}: {:?}", a.errors);
    ran.values["a"].matches("suc").count()
}

/// What stops the same text, or is said of `a`: the message, and the text at its place.
#[track_caller]
fn refused_under(fault: Fault, head: &str, body: &str) -> (String, String) {
    let src = format!("{head}abbrev a : ℕ\na = {body}\n");
    let ran = run_among(move || with_words(fault), &[], &src);
    let e = match &ran.checked.stopped {
        Some(e) => e,
        None => (ran.checked.decls.last().and_then(|a| a.errors.first()))
            .unwrap_or_else(|| panic!("{body}: accepted")),
    };
    (e.message.finding(), e.span.text(&src).to_string())
}

#[track_caller]
fn refused(head: &str, body: &str) -> (String, String) {
    refused_under(Fault::None, head, body)
}

fn formatted_under(fault: Fault, src: &str) -> Result<String, String> {
    let src = src.to_string();
    super::with_large_stack(move |stack| {
        format_with(&src, stack, &with_words(fault)).map_err(|e| e.message.finding())
    })
}

fn formatted(src: &str) -> Result<String, String> {
    formatted_under(Fault::None, src)
}

// ------------------------------------------------------------------- the rule, on characters alone

fn comment_texts(src: &str) -> Vec<&str> {
    (comments(src, Span::new(0, src.len())).into_iter())
        .map(|c| c.text(src))
        .collect()
}

#[test]
fn what_is_a_comment() {
    for (src, found) in [
        ("a -- b\nc", vec!["-- b"]),
        ("--", vec!["--"]),
        ("a ---b", vec!["---b"]),
        // inside a run, as in antt's names
        ("a--b x-->y i-- ⟦--x⟧", vec![]),
        // after a delimiter, but for the one that opens an escaped name
        (
            "(--a\n)--b\n{--c-}\n}--d\n.--e\n;--f\n,--g\n@--h\n\"--i\n»--j",
            vec![
                "--a", "--b", "{--c-}", "--d", "--e", "--f", "--g", "--h", "--i", "--j",
            ],
        ),
        ("«--x» y", vec![]),
        // a block comment opens anywhere, and nests
        ("a{- b {- c -} d -}e", vec!["{- b {- c -} d -}"]),
        ("{--}x", vec!["{--}"]),
        ("{-}-}x", vec!["{-}-}"]),
        // inside one, only the two signs count, byte by byte
        ("{- x--} -}", vec!["{- x--}"]),
        ("{- -- -} x", vec!["{- -- -}"]),
        ("-- {- \nx", vec!["-- {- "]),
        ("x -} y", vec![]),
        // what nothing closes runs to the end
        ("a {- b", vec!["{- b"]),
    ] {
        assert_eq!(comment_texts(src), found, "{src:?}");
    }
    // what stands before a stretch's first byte is looked at
    assert_eq!(comments("a--b", Span::new(1, 4)), vec![]);
    assert_eq!(comments("a --b", Span::new(2, 5)), vec![Span::new(2, 5)]);
}

/// After which characters `--` begins a comment is a closed list, which a host can mirror. Every character is asked.
#[test]
fn dashes_begin_a_comment_after_a_closed_list_of_characters() {
    let list = [
        ' ', '\n', '(', ')', '{', '}', '⦃', '⦄', '.', ';', ',', '@', '"', '»',
    ];
    let mut differ = 0;
    for c in (0..=0x10_FFFF).filter_map(char::from_u32) {
        let listed = list.contains(&c);
        let the_old_rule = !(crate::token::is_name_char(c) || c == '«');
        let forbidden = antt_text::lexer::is_forbidden(c);
        assert!(listed == the_old_rule || forbidden, "{c:?}");
        assert!(!(listed && forbidden), "{c:?}");
        differ += usize::from(listed != the_old_rule);
        let src = format!("{c}-- x");
        let want = Vec::from_iter(listed.then(|| Span::new(c.len_utf8(), src.len())));
        // as the character before a stretch
        let found = comments(&src, Span::new(c.len_utf8(), src.len()));
        assert_eq!(found, want, "{c:?}");
        // and within one (but `{-` opens a block comment, and of three dashes the first two begin the comment)
        if c != '{' && c != '-' {
            assert_eq!(comments(&src, Span::new(0, src.len())), want, "{c:?}");
        }
    }
    assert!(
        differ > 1000,
        "the old rule took dashes after each forbidden character: {differ}"
    );
    assert_eq!(comment_texts("-- x"), ["-- x"]);
    // such a character is refused wherever it stands, whatever the dashes after it are taken for: in code, in a comment,
    // in a quoted text and in a plug-in's body
    for src in [
        "x = y\t-- c\n",
        "x = y -- a\t-- c\n",
        "x = \"a\t-- c\"\n",
        "from Rattle.b use syntax ⟦◌⟧\nx = ⟦y\t-- ⟧\n z⟧\n",
        "from Rattle.b use syntax ⟦◌⟧\nx = ⟦y\t-- c⟧\n",
    ] {
        let e = lex(src).expect_err(src);
        assert!(e.render(src).contains("tab character"), "{}", e.render(src));
    }
    // a host's own text may hold one, right before a stretch of antt's: there the dashes are refused, and the character,
    // which is not drawn, is named
    let host = "fn f() {\t-- c\n x }";
    let at = Span::new(host.find('-').unwrap(), host.len() - 2);
    let e = uses_in_term(host, at, &[]).expect_err("dashes after a tab");
    let said = e.message.finding();
    assert!(
        said.contains("right after a character that no text of antt's may hold (tab character (U+0009)) is not a comment"),
        "{said}"
    );
}

/// The comments that the lexer found: its trivia.
fn lexed_comments(toks: &Tokens) -> Vec<Span> {
    (toks.trivia.iter())
        .filter_map(|t| match t {
            Trivium::Comment(at) => Some(*at),
            Trivium::Blank(_) => None,
        })
        .collect()
}

/// On a text that the lexer accepts and that holds no use of imported syntax, its comments are the rule's. (In a raw body nothing is a
/// comment of antt's: [`a_raw_body_is_its_plugins_comments_and_quotes_included`].)
#[test]
fn the_lexer_finds_the_comments_that_the_rule_finds() {
