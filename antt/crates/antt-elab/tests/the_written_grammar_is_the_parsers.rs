// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Appendix A of the elaborator's specification (docs/elaborator/appendix-grammar-and-names.md) is the grammar that `parse.rs` reads. This program reads
//! the appendix, turns it into plain rules, and holds an Earley recognizer over those rules to the parser: what the parser reads the grammar derives, and
//! what the grammar derives the parser reads, except for the conditions that the appendix lists above the grammar.

#[allow(dead_code)] // (this program uses a part of the generator)
mod common;

use antt_elab::token::TokKind::{self, *};
use antt_elab::token::{Token, lex};
use antt_text::hashed::Set;
use common::Rng;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

const MEND: &str =
    "if the parser is right, mend Appendix A in docs/elaborator/appendix-grammar-and-names.md";

/// Names that are words only where the grammar quotes them.
const WORDS_BY_POSITION: [&str; 9] = [
    "pattern",
    "instance",
    "instances",
    "syntax",
    "←",
    "*",
    "+",
    "⊔",
    "≥",
];

/// Whether a token of this kind and this text is a certain terminal.
type Is = dyn Fn(TokKind, &str) -> bool;

/// The terminals that are not quoted, as the appendix's legend names them, each with the text that `spell` writes for it (none for what layout or the lexer writes).
const CLASSES: [(&str, &str, &Is); 15] = [
    ("Name", "x", &|k, _| k == Name),
    ("QName", "a.b", &|k, _| k == QName),
    ("Numeral", "0x7", &|k, _| matches!(k, Numeral(_))),
    ("BigNumeral", "9999999999", &|k, _| k == BigNumeral),
    (
        "Digits",
        "7",
        &|k, text| matches!(k, Numeral(n) if text == n.to_string()),
    ),
    ("Text", "\"t\"", &|k, _| k == Text),
    ("Proj", ".f", &|k, _| matches!(k, ProjName | ProjNum(_))),
    ("Hole", "?", &|k, _| matches!(k, Hole | NamedHole)),
    ("LevelBlank", "?ℓ1", &|_, text| {
        (text.strip_prefix("?ℓ"))
            .is_some_and(|n| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()))
    }),
    ("SyntaxOpen", "⟦", &|k, _| k == SyntaxOpen),
    ("SyntaxBody", "", &|k, _| k == SyntaxBody),
    ("SyntaxClose", "⟧", &|k, _| k == SyntaxClose),
    ("⟨", "", &|k, _| k == VOpen),
    (";;", "", &|k, _| k == VSep),
    ("⟩", "", &|k, _| k == VClose),
];

/// The refusals that the appendix lists as what its rules cannot say, each with a text that the grammar derives and the parser refuses under that code.
const CONDITIONS: [(&str, &str); 12] = [
    ("space-round-the-dot-of-a-group", "use a .{b}"),
    ("second-module-line", "module {a}\nmodule {b}"),
    ("hole-given-to-a-module", "use (a ?)"),
    ("two-dots-beside-more", "module {a}\nuse (a ..)"),
    (
        "no-line-for-a-named-block",
        "mod a where\n  use P.{syntax ⟦◌⟧}",
    ),
    ("header-line-below-a-declaration", "f = x\nuse a"),
    ("use-above-its-block", "f = x\nuse a\nmod a where\n  f = x"),
    ("group-outside-the-header", "f = λ x.{a = b}"),
    ("package-elsewhere-in-a-header", "use a.{package.b}"),
    ("hole-in-the-value-of-an-open", "open ? use {a}"),
    ("comma-after-a-cofibration", "f : [ a, ] → b"),
    (
        "open-not-under-its-field",
        "record R : T where open f use *",
    ),
];

/// The class of the texts that the parser refuses and the grammar derives only by reading a bare `←` as a `Name`.
const ARROW: &str = "← as a name";

/// The same for a `∀` before a name, in a cofibration.
const FOR_ALL: &str = "∀ as a name";

/// Forms that no other text of [`texts`] holds.
const CORNERS: &str = "use P.{syntax ⟦◌⟧, syntax ⟪◌⟫ as ⦅◌⦆}
pattern unfoldable abbrev mutual
  g : T
module _ where
mod _ where
record O : T where
  a : T
  open a use {b}
x = unfold a b in λ (a b c : T). coe r s (i. A) coe r s (i. A) λ y. ⟦ a ⟧ ⦅ b ⦆.f.0
unfolding k = (a, b.c,)
pub instances s = (a, b)
pub y = record ? { } record _ { } hcom r s [ φ ] [ ]
pub z a b = record c { a.b = c; d = e; }
w = f a coe r s (i. A) λ y. y
v = f do a
    b → g do a
    b c do a
    b c d λ y. y
u = f do a
    b coe r s (i. A) λ y. y
t = f do a
    b
record { a = c } = b
use (p a)
unfoldable pub use (p a) as q
use p a
use p a as q
from p a use
from p a use x, y as z, syntax s, syntax s as t,
open p use x
open p use x, y, z,
record R : T where
  f : T
  open f use x
";

/// Headers, one text each, since a text has one `module` line.
const HEADERS: [&str; 9] = [
    "mod a where",
    "mod b {a} (x : T) (y : T) where\nf = x",
    "mod a (x : T) where\nuse p",
    "module {a}\nuse (p {a})\nuse (p.q {a, 0}) as r\nuse (p {a, a, a,}).{}\nuse (p {a}).{x}\nuse (p {a}).{x, y, z,}",
    "module {a} (x : T) {y : T}",
    "module (x : T)",
    "module (x : T) {y : T}",
    "use (p ..).{x}\nfrom p use *\nfrom p use * as x\nfrom p use x",
    "pub mod b where\n  use p\nmod c where\n  use p\n  use q\n  use r\npub mod d {u} (x : T) (y : T) where\n  f = x\n  use t\n  g = x\nmod d {u} x {y} ⦃z⦄ where\n  f = x\nmod e where\n  f = x\nuse e",
];

#[derive(Clone, Copy, PartialEq)]
enum Sym {
    Non(usize),
    Tok(usize),
    /// the next token is not this terminal
    Not(usize),
}

struct Rule {
    of: usize,
    rhs: Vec<Sym>,
    /// the alternative as the appendix writes it
    says: String,
    /// a bit for each terminal that can begin what it derives, and [`EMPTY`] if that can be empty
    begins: u128,
    /// the depth of its least deep derivation
    depth: usize,
}

const EMPTY: u128 = 1 << 127;

/// A rule, how much of it is read, and where it began.
type Item = (usize, usize, usize);

/// A rule, and a place in it.
type Step = (usize, usize);

/// Plain rules. Nonterminal 0 is `file`. A group, and a `?`, `*` or `+` with what it repeats, is a nonterminal with no name.
#[derive(Default)]
struct Grammar {
    terminals: Vec<(String, Box<Is>)>,
    names: Vec<String>,
    rules: Vec<Rule>,
    /// the rules of each nonterminal
    of: Vec<Vec<usize>>,
    /// where each nonterminal stands
    within: Vec<Vec<Step>>,
}

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

/// The text above the grammar, and the grammar.
fn appendix() -> (String, Grammar) {
    let page = root().join("docs/elaborator/appendix-grammar-and-names.md");
    let page = std::fs::read_to_string(page).expect("the appendix is readable");
    let parts: Vec<&str> = page.split("```").collect();
    let mut words: Vec<&str> = Vec::new();
    for line in parts[1].lines() {
        let mut rest = line.split("--").next().unwrap_or_default().trim();
        while let Some(c) = rest.chars().next() {
            let len = match c {
                '\'' => 2 + rest[1..].find('\'').expect("a closing quote"),
                '(' | ')' | '|' | '?' | '*' | '+' | '!' => 1,
                _ => (rest.find(|c| " ()|?*+".contains(c))).unwrap_or(rest.len()),
            };
            words.push(&rest[..len]);
            rest = rest[len..].trim_start();
        }
    }
    let mut g = Grammar::default();
    let heads: Vec<usize> = (1..words.len()).filter(|&i| words[i] == "::=").collect();
    for name in heads.iter().map(|at| words[at - 1].to_string()) {
        assert!(!g.names.contains(&name), "`{name}` stands twice: {MEND}");
        g.nonterminal(name);
    }
    assert_eq!(g.names[0], "file", "the first rule must be `file`: {MEND}");
    for (n, &at) in heads.iter().enumerate() {
        let end = heads.get(n + 1).map_or(words.len(), |next| next - 1);
        let rest = g.alternatives(n, words[at - 1], &words[at + 1..end]);
        assert!(rest.is_empty(), "a stray `)` in `{}`: {MEND}", g.names[n]);
    }
    while g.measure() {}
    (parts[0].to_string(), g)
}

impl Grammar {
    fn terminal(&mut self, written: &str) -> usize {
        if let Some(known) = self.terminals.iter().position(|t| t.0 == written) {
            return known;
        }
        let word = written.trim_matches('\'').to_string();
        let quoted = word != written;
        // (behind `{!`, since `!}` is a token only there)
        let toks = lex(&format!("{{! {word}")).map_or(Vec::new(), |lexed| lexed.toks);
        let kind = toks.get(1).filter(|_| toks.len() == 3).map(|t| t.kind);
        let is: Box<Is> = match (CLASSES.iter().find(|c| c.0 == written), kind) {
            (Some(class), _) => Box::new(class.2),
            // (the lexer tells where it is a word)
            _ if word == "from" => Box::new(|k, _| k == Rw(antt_elab::token::Rw::From)),
            (_, Some(Name)) if quoted && WORDS_BY_POSITION.contains(&&*word) => {
                Box::new(move |k, text| k == Name && text == word)
            }
            (_, Some(kind)) if quoted && kind != Name => Box::new(move |k, _| k == kind),
            _ => panic!(
                "`{written}` is no token, no class and no word by position: {MEND}, or add it to CLASSES or WORDS_BY_POSITION in this file"
            ),
        };
        self.terminals.push((written.to_string(), is));
        self.terminals.len() - 1
    }

    fn nonterminal(&mut self, name: String) -> usize {
        self.names.push(name);
        self.of.push(Vec::new());
        self.within.push(Vec::new());
        self.names.len() - 1
    }

    fn rule(&mut self, of: usize, rhs: Vec<Sym>, says: String) {
        self.of[of].push(self.rules.len());
        for (k, sym) in rhs.iter().enumerate() {
            if let Sym::Non(n) = *sym {
                self.within[n].push((self.rules.len(), k));
            }
        }
        let (begins, depth) = (0, 99);
        self.rules.push(Rule {
            of,
            rhs,
            says,
            begins,
            depth,
        });
    }

    /// Reads the alternatives of `of`, which stands in the production `name`, up to a `)` that closes nothing. Gives the words from there on.
    fn alternatives<'w>(&mut self, of: usize, name: &str, all: &'w [&'w str]) -> &'w [&'w str] {
        let said = |from: &[&str], to: &[&str]| from[..from.len() - to.len()].join(" ");
        let (mut rhs, mut began, mut words) = (Vec::new(), all, all);
        loop {
            let here = words;
            let mut sym = match *words {
                [] | ["|" | ")", ..] => {
                    let says = format!("`{}` in `{name}`", said(began, words));
                    self.rule(of, std::mem::take(&mut rhs), says);
                    let ["|", rest @ ..] = words else {
                        return words;
                    };
                    (words, began) = (rest, rest);
                    continue;
                }
                ["(", ..] => {
                    let group = self.nonterminal(String::new());
                    words = self.alternatives(group, name, &words[1..]);
                    assert!(!words.is_empty(), "an open `(` in `{name}`: {MEND}");
                    Sym::Non(group)
                }
                ["!", word, ..] => {
                    words = &words[1..];
                    Sym::Not(self.terminal(word))
                }
                [word, ..] if word.starts_with(|c: char| c.is_ascii_lowercase()) => {
                    let known = self.names.iter().position(|n| n == word);
                    Sym::Non(known.unwrap_or_else(|| panic!("`{word}` is not defined: {MEND}")))
                }
                [word, ..] => Sym::Tok(self.terminal(word)),
            };
            words = &words[1..];
            if let [times @ ("?" | "*" | "+"), rest @ ..] = words {
                words = rest;
                let (new, it) = (self.nonterminal(String::new()), said(here, words));
                let (fewest, more) = match *times {
                    "?" => (vec![], vec![sym]),
                    "*" => (vec![], vec![Sym::Non(new), sym]),
                    _ => (vec![sym], vec![Sym::Non(new), sym]),
                };
                self.rule(new, fewest, format!("`{it}` in `{name}`, at its fewest"));
                self.rule(new, more, format!("`{it}` in `{name}`, once more"));
                sym = Sym::Non(new);
            }
            rhs.push(sym);
        }
    }

    /// One round of working out [`Rule::begins`] and [`Rule::depth`]. Whether it changed anything.
    fn measure(&mut self) -> bool {
        let mut changed = false;
        for k in 0..self.rules.len() {
            let (mut begins, mut depth) = (EMPTY, 0);
            for sym in &self.rules[k].rhs {
                let bits = match *sym {
                    Sym::Tok(t) => 1 << t,
                    Sym::Not(_) => EMPTY,
                    Sym::Non(n) => {
                        let rules = || self.of[n].iter().map(|&r| &self.rules[r]);
                        depth = depth.max(rules().fold(99, |d, r| d.min(r.depth + 1)));
                        rules().fold(0, |bits, r| bits | r.begins)
                    }
                };
                if begins & EMPTY != 0 {
                    begins = begins & !EMPTY | bits;
                }
