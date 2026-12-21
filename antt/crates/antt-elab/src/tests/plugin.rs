// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Plug-in namespaces and syntax imports (`crate::plugin`), with a toy plug-in
//! that owns the root `Sample`.
//!
//! The toy's language is sums of numerals:
//!
//! ```text
//! e ::= 'let' x '=' e 'in' e | t ('+' t)*
//! t ::= digits | x | '(' e ')' | '⟦' e '⟧' | '{' antt term '}' | '⌜' antt term '⌝'
//!     | '?' | 'Type' | 'oops' | 'alien' | 'const' t | 'despite' '{' antt term '}' t
//!     | 'nowhere' | 'beyond' | 'unbound' | 'notcon' | 'astray'
//!     | 'first' | 'keeps' | 'kept' | 'cap' | 'peeks' | 'forged' | 'poly' | 'helped' | 'takes' | 'panics'
//!     | 'away' t | 'back' t | 'reading' '{' antt term '}' t | 'calling' word '{' text '}' t
//! ```
//!
//! A numeral is built from `Sample.Nat`'s constructors and a sum from its `◌+◌`. A name is one that
//! the toy's own `let` binds. `{…}` is handed back to antt; `⌜…⌝`
//! too, delimiters and all. `?` is a hole; `Type` builds a universe, which is ill-typed where a number
//! is wanted; `oops` is refused by the plug-in at the word; `alien` misuses the builder; `const t` is
//! `λ a b c. t`, three binders that stand for nothing written. The last five are a plug-in's bugs that
//! the builder cannot see: a global that is no row, a node placed past the text, a variable that
//! nothing binds, a function among a constructor's candidates, and a term asked for past the text.
//! `cap` names a variable at the place of the `n` of the text's first `λ n`, and `peeks` asks for the term
//! at that place: both outside the use. `forged` names that variable through a name table of its own.
//! `keeps` remembers the node that it builds, and `kept` returns that node
//! again, wherever it stands. `first` is `Sample.Pair.both.first`, its label a name that stands
//! nowhere in the text. `poly` is the type `{A : Type 0} → A → A`, whose `A` stands nowhere in the text either.
//! `helped` adds a clause to the declaration around the use, with a `where`-function that the test has
//! laid ready, which is not a plug-in's to do. `takes` puts a group that the test has laid ready in the
//! place of the group that it is lent, closes the lent one itself as a `where`-function over the
//! `where`-function laid ready, and lays the result ready for `helped`. `away t` puts that group in the place
//! of the lent one too, keeps the lent one, and is `t`; `back t` puts the kept one back in its place and is `t`.
//! `despite {…} t` asks antt for the term in the braces, drops what comes of that, a refusal or a panic too,
//! and is `t`. `reading {…} t` asks antt where the braces' text ends, has antt read it if it is told, drops every refusal, and is `t`. `calling CALL {…} t` makes the
//! call CALL of its scope, drops what it is told, leaves the braces' text unread, and is `t`. `panics` panics.
//!
//! Its modules: `Sample.Nat` (ordinary exports only); `Sample.Arith` (an ordinary export, `⟦◌⟧`, and
//! `⌜◌⌝`, whose body is ANTT, and at which the brackets inside it are bound: each becomes a variable,
//! and the term is wrapped in a `let` for each); `Sample.Twice` (`⟦◌⟧`, each numeral doubled);
//! `Sample.Skeleton` (a text of names whose terms are all built); `Sample.Broken` (a skeleton with a
//! declaration that is rejected); `Sample.Wild` (a skeleton with a malformed node).

use super::nm;
use crate::build::{Argument, Bind, Group, LamBind, Let, LetBind, Level, Node, Var};
use crate::elab::error::ElabErrorKind as EK;
use crate::fmt::{FmtScope, Place};
use crate::hash::Map;
use crate::plugin::{
    Bracket, BuiltModule, Plugin, PluginModule, Plugins, Refusal, Scope, WithPlugins, body_end,
    delimiters, pair_end,
};
use crate::session::{
    Cache, CheckOptions, Checked, LibraryChecked, MemoryModules, ModuleOrigin, Status,
    check_modules, check_with,
};
use crate::span::Span;
use crate::token::{TokKind, lex};
use antt_text::digest::Hashed as _;
use std::sync::Arc;

const NAT: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ninfixl 6 ◌+◌\nabbrev pub ◌+◌ : ℕ → ℕ → ℕ\nzero + n = n\nsuc m + n = suc (m + n)\n";

const ARITH: &str =
    "from Sample.Nat use ℕ, zero, suc\n\nabbrev pub three : ℕ\nthree = suc (suc (suc zero))\n";

const PAIR: &str = "from Sample.Nat use ℕ, zero, suc\n\npub record Pair : Type 0 where\n  pub first : ℕ\n  pub second : ℕ\n\nabbrev pub both : Pair\nboth = record { first = suc zero; second = zero }\n";

const SKELETON: &str = "from Sample.Nat use ℕ\nfrom Sample.Arith use syntax ⟦◌⟧\n\nabbrev pub five : ℕ\nfive = ⟦2 + 3⟧\n";

const BROKEN: &str = "from Sample.Nat use ℕ\nfrom Sample.Arith use syntax ⟦◌⟧\n\nabbrev pub fine : ℕ\nfine = ⟦1⟧\n\nabbrev pub five : ℕ\nfive = ⟦Type⟧\n";

const WILD: &str = "from Sample.Nat use ℕ\nfrom Sample.Arith use syntax ⟦◌⟧\n\nabbrev pub fine : ℕ\nfine = ⟦1⟧\n\nabbrev pub wild : ℕ\nwild = ⟦nowhere⟧\n";

/// The toy. `scale` multiplies every numeral and is part of each module's identity, so a test can
/// change what the plug-in says under a text that stays the same.
pub(crate) struct Toy {
    pub(crate) scale: u32,
    /// whether the identity says what `scale` is: a plug-in that forgets to is at fault
    pub(crate) honest: bool,
    /// how many times `build` was called, and how deep in one another at most
    pub(crate) calls: crate::tests::cells::Cell<(u32, u32)>,
    depth: crate::tests::cells::Cell<u32>,
    /// while set: a `⟦…⟧` is not built where it stands. It becomes a use of a variable minted at its
    /// opener, which is left with the group, with its body's place, for whoever set this to bind
    pub(crate) hoisting: crate::tests::cells::Cell<bool>,
    /// [`Bracket::file`] of each call of `build`
    pub(crate) files: crate::tests::cells::RefCell<Vec<Option<String>>>,
}

thread_local! {
    /// the handles of the nodes that the word `keeps` has built, in whatever session of this thread, less those that `kept` has taken, the last
    /// first. (A file's text is read twice, with nothing elaborated and then for its check, so each word of it is met twice.)
    static KEPT: std::cell::RefCell<Vec<Node>> = const { std::cell::RefCell::new(Vec::new()) };
    /// what the word `helped` gives to the clause that it adds: a `where`-function, and the name that
    /// declares it
    static HELPER: std::cell::RefCell<Option<(crate::build::WhereFunction<'static>, crate::names::NameRef<'static>)>> =
        const { std::cell::RefCell::new(None) };
    /// the groups that the words `takes` and `away` leave in the place of the one that they are lent, one each time
    static SPARE: std::cell::RefCell<Vec<Group<'static>>> = const { std::cell::RefCell::new(Vec::new()) };
    /// the lent group that the word `away` took out of its place
    static AWAY: std::cell::RefCell<Option<Group<'static>>> = const { std::cell::RefCell::new(None) };
    /// the call of its scope that first told the word `reading` of a limit, on this thread
    static FIRST_LIMIT: std::cell::Cell<Option<&'static str>> = const { std::cell::Cell::new(None) };
}

impl Toy {
    pub(crate) fn new(scale: u32) -> Toy {
        Toy {
            scale,
            honest: true,
            calls: Default::default(),
            depth: Default::default(),
            hoisting: Default::default(),
            files: Default::default(),
        }
    }
}

/// A reader of one body: the text, where it stands, and where the body ends.
struct Reader<'s, 'c, 'x, 'a, 't> {
    src: &'s str,
    at: usize,
    end: usize,
    factor: u32,
    /// what the toy's own `let`s bind, innermost last
    bound: Vec<(&'s str, Var<'t>)>,
    cx: &'c mut Scope<'x, 'a, 't>,
}

impl<'s> Reader<'s, '_, '_, '_, '_> {
    fn skip(&mut self) {
        while self.at < self.end && self.src[self.at..].starts_with([' ', '\n']) {
            self.at += 1;
        }
    }

    fn eat(&mut self, word: &str) -> bool {
        self.skip();
        let found = self.src[self.at..self.end].starts_with(word);
        if found {
            self.at += word.len();
        }
        found
    }

    fn global(&mut self, name: &str, at: Span) -> Result<Node, Refusal> {
        let found = self.cx.export("Sample.Nat", &nm(name));
        let [g] = found.as_slice() else {
            return Err(Refusal::new(
                at,
                format!("Sample.Nat exports no one `{name}`"),
            ));
        };
        let is_con = (self.cx.global(*g))
            .is_some_and(|e| matches!(e.kind, crate::scope::GlobalKind::Con { .. }));
        Ok(match is_con {
            true => self.cx.group().constructor_ref(found, at),
            false => self.cx.group().global(*g, at),
        })
    }

    /// The word that stands next.
    fn word(&mut self) -> (&'s str, Span) {
        self.skip();
        let word = &self.src[self.at..self.end];
        let word = &word[..word.find([' ', '\n', '+', '=', ')']).unwrap_or(word.len())];
        let at = Span::new(self.at, self.at + word.len());
        self.at += word.len();
        (word, at)
    }

    fn sum(&mut self) -> Result<Node, Refusal> {
        self.skip();
        let start = self.at;
        if self.eat("let ") {
            let (x, at) = self.word();
            let var = (self.cx.var(&nm(x), at)).map_err(|e| Refusal::new(e.at, e.why))?;
            if !self.eat("=") {
                return Err(Refusal::new(Span::at(self.at), "the toy expected `=`"));
            }
            let val = self.sum()?;
            if !self.eat("in") {
                return Err(Refusal::new(Span::at(self.at), "the toy expected `in`"));
            }
            self.bound.push((x, var));
            let body = self.sum();
            self.bound.pop();
            let parts = Let {
                pat: LetBind::Name(var),
                ty: None,
                value: val,
                body: body?,
            };
            return Ok(self.cx.group().let_(parts, Span::new(start, self.at)));
        }
        let mut left = self.term()?;
        while self.eat("+") {
            let right = self.term()?;
            let at = Span::new(start, self.at);
            let plus = self.global("◌+◌", at)?;
            let g = self.cx.group();
            let half = g.app(plus, Argument::Explicit(left), at);
            left = g.app(half, Argument::Explicit(right), at);
        }
        Ok(left)
    }

    /// What stands between `open`, just read, and its `close`.
    fn inside(&mut self, open: &str, close: &str) -> Result<Span, Refusal> {
        let from = self.at;
        let to = body_end(&self.src[..self.end], from, open, close)
            .ok_or_else(|| Refusal::new(Span::new(from - open.len(), from), "not closed"))?;
        self.at = to + close.len();
        Ok(Span::new(from, to))
    }

    fn term(&mut self) -> Result<Node, Refusal> {
        self.skip();
        let start = self.at;
        if self.eat("(") {
            let e = self.sum()?;
            return match self.eat(")") {
                true => Ok(e),
                false => Err(Refusal::new(Span::at(self.at), "the toy expected `)`")),
            };
        }
        if self.eat("⟦") {
            let within = self.inside("⟦", "⟧")?;
            let (at, end) = (self.at, self.end);
            (self.at, self.end) = (within.start as usize, within.end as usize);
            let e = self.whole();
            (self.at, self.end) = (at, end);
            return e;
        }
        if self.eat("{") {
            let within = self.inside("{", "}")?;
            return self.cx.term(within);
        }
        if self.eat("⌜") {
            self.inside("⌜", "⌝")?;
            return self.cx.term(Span::new(start, self.at));
        }
        let (word, at) = self.word();
        if let Some((_, var)) = self.bound.iter().rev().find(|(x, _)| *x == word) {
            return Ok(self.cx.group().local(*var, at));
        }
        match word {
            "?" => Ok(self.cx.group().hole(None, None, at)),
            "Type" => Ok(self.cx.group().universe(Level::num(0), at)),
            "oops" => Err(Refusal::new(at, "the toy does not like `oops`")),
            // (a constructor with no candidates: the builder refuses the shape)
            "alien" => Ok(self.cx.group().constructor_ref(Vec::new(), at)),
            "nowhere" => Ok((self.cx.group()).global(crate::ast::GlobalId(9_999_999), at)),
            "beyond" => {
                let past = Span::new(self.src.len() + 5, self.src.len() + 9);
                Ok(self.cx.group().universe(Level::num(0), past))
            }
            "unbound" => {
                let x = self.cx.generated(&nm("x"), at).expect("a name, at a place");
                Ok(self.cx.group().local(x, at))
            }
            "notcon" => {
                let plus = self.cx.export("Sample.Nat", &nm("◌+◌"));
                Ok(self.cx.group().constructor_ref(plus, at))
            }
            "astray" => (self.cx).term(Span::new(self.src.len() + 5, self.src.len() + 9)),
            "cap" | "peeks" | "forged" => {
                let n = self.src.find("λ n").expect("a λ") + "λ ".len();
                let n = Span::new(n, n + 1);
                if word == "forged" {
                    let mut own = crate::names::NameTable::unbranded(self.src);
                    let var = Var::named(&mut own, &nm("n"), n).expect("a name");
                    return Ok(self.cx.group().local(var.of_any_table(), at));
                }
                // (What the plug-in is handed has the place and the use in hand as data. The report has neither: told at that place, the refusal is blamed on the plug-in.)
                let is_the_use = |start: u32, end: u32| {
                    let used = &self.src[start as usize..end as usize];
                    used.starts_with('⟦') && used.ends_with('⟧') && used.contains(word)
                };
                if word == "peeks" {
                    let refused = self.cx.term(n);
                    use crate::matter::{Matter, scope::Finding};
                    let found = refused.as_ref().err().and_then(|r| r.message.matter());
                    let Some(Matter::Scope(found)) = found else {
                        panic!("no matter: {refused:?}")
                    };
                    assert!(
                        matches!(**found, Finding::OutsideTheUseInHand { start, end, use_start, use_end }
                            if (start, end) == (n.start, n.end) && is_the_use(use_start, use_end)),
                        "{found:?}"
                    );
                    return refused;
                }
                let var = (self.cx.var(&nm("n"), n)).map_err(|e| {
                    assert!(
                        matches!(*e.why, crate::names::WhyNoName::OutsideTheUseInHand { start, end, use_start, use_end }
                            if (start, end) == (n.start, n.end) && is_the_use(use_start, use_end)),
                        "{e:?}"
                    );
                    Refusal::new(e.at, e.why)
                })?;
                Ok(self.cx.group().local(var, at))
            }
            "keeps" => {
                let kept = self.global("zero", at)?;
                KEPT.with(|k| k.borrow_mut().push(kept));
                self.global("zero", at)
            }
            "kept" => Ok(KEPT
                .with(|k| k.borrow_mut().pop())
                .expect("`keeps` came first")),
            "helped" => {
                let (helper, go) = HELPER.with(|h| h.take()).expect("the test laid one ready");
                let g = self.cx.group();
                let body = g.where_ref(go.of_any_table(), at);
                g.clause(
                    crate::build::Lhs::Alias,
                    body,
                    vec![helper.of_any_table()],
                    at,
                );
                self.global("zero", at)
            }
            "takes" => {
                let (helper, go) = HELPER.with(|h| h.take()).expect("the test laid one ready");
                let taken = SPARE
                    .with(|s| s.borrow_mut().pop())
                    .expect("the test laid one ready");
                let mut taken =
                    std::mem::replace(self.cx.group(), taken.of_any_table()).of_any_table();
                let body = taken.placeholder(at);
                taken.clause(crate::build::Lhs::Alias, body, vec![helper], at);
                let ty = taken.placeholder(at);
                if let Ok(over) = taken.where_function(go, ty) {
                    HELPER.with(|h| h.replace(Some((over, go))));
                }
                Ok(self.cx.group().placeholder(at))
            }
            "despite" => {
                if !self.eat("{") {
                    return Err(Refusal::new(Span::at(self.at), "the toy expected `{`"));
                }
                let within = self.inside("{", "}")?;
                let cx = &mut *self.cx;
                let _ = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| cx.term(within)));
                self.term()
            }
            // `reading {text} rest`: the toy asks its scope where the antt text behind the `{` ends. If it is told, it has antt read that text, and drops
            // what comes of that. If it is refused, it drops the refusal and leaves the text unread. Then it goes on with `rest`.
            "reading" => {
                if !self.eat("{") {
                    return Err(Refusal::new(Span::at(self.at), "the toy expected `{`"));
                }
                let from = self.at;
                self.inside("{", "}")?;
                let refused = match self.cx.antt(from, "}") {
                    Ok(end) => (self.cx.term(Span::new(from, end)).err()).map(|r| ("term", r)),
                    Err(refusal) => Some(("antt", refusal)),
                };
                if let Some((call, refusal)) = refused
                    && refusal.kind == crate::scope::ScopeErrorKind::ResourceLimit
                {
                    FIRST_LIMIT.with(|first| first.set(first.get().or(Some(call))));
                }
                self.term()
            }
            // `calling CALL {text} rest`: the toy makes the call CALL of its scope, drops what it is told, leaves `text` unread and goes on with
            // `rest`. A CALL that begins `ok-` is made so that antt accepts it, every other so that antt refuses it.
            "calling" => {
                let (call, _) = self.word();
                if !self.eat("{") {
                    return Err(Refusal::new(Span::at(self.at), "the toy expected `{`"));
                }
                let within = self.inside("{", "}")?;
                // (before the use in hand; past the end of the text)
                let (outside, beyond) = (
                    Span::new(0, 1),
                    Span::new(self.src.len() + 5, self.src.len() + 9),
                );
                let (from, written) = (within.start as usize, nm(within.text(self.src)));
                let (other, cx) = (nm("other"), &mut *self.cx);
                let refused = match call {
                    "ok-antt" => cx.antt(from, "}").is_err(),
                    "ok-name" => cx.name(&written, within).is_err(),
                    // (the same door, handed the one atom of those characters)
                    "ok-atom" => {
                        let atom =
                            crate::names::Name::atom(within.text(self.src)).expect("an atom");
                        cx.name(&atom, within).is_err()
                    }
                    "ok-generated" => cx.generated(&other, within).is_err(),
                    "ok-given" => cx.given(&other, within).is_err(),
                    "ok-given_var" => cx.given_var(&other, within).is_err(),
                    "antt-outside" => cx.antt(0, "}").is_err(),
                    // (at the `}`, which closes nothing, before the word comes)
                    "antt-unended" => cx.antt(from, "never").is_err(),
                    "name-outside" => cx.name(&other, outside).is_err(),
                    "name-elsewhere" => cx.name(&other, within).is_err(),
                    "var" => cx.var(&other, within).is_err(),
                    "generated" => cx.generated(&other, beyond).is_err(),
                    "given" => cx.given(&other, beyond).is_err(),
                    "given_var" => cx.given_var(&other, beyond).is_err(),
                    _ => panic!("the toy knows no call `{call}`"),
                };
                assert_eq!(
                    refused,
                    !call.starts_with("ok-"),
                    "whether antt refused the toy's call `{call}`"
                );
                self.term()
            }
            "away" => {
                let other = SPARE
                    .with(|s| s.borrow_mut().pop())
                    .expect("the test laid one ready");
                let lent = std::mem::replace(self.cx.group(), other.of_any_table());
                AWAY.with(|a| a.replace(Some(lent.of_any_table())));
                self.term()
            }
            "back" => {
                let lent = AWAY.with(|a| a.take()).expect("`away` came first");
                *self.cx.group() = lent.of_any_table();
                self.term()
            }
            "panics" => panic!("the toy panics at the word `panics`"),
            "first" => {
                let [both] = self.cx.export("Sample.Pair", &nm("both"))[..] else {
                    return Err(Refusal::new(at, "Sample.Pair exports no one `both`"));
                };
                let label = self.cx.given(&nm("first"), at).expect("a name, at a place");
                let g = self.cx.group();
                let both = g.global(both, at);
                Ok(g.proj(both, label, at))
            }
            "poly" => {
                let a = self.cx.given_var(&nm("A"), at).expect("a name, at a place");
                let g = self.cx.group();
                let implicit = Bind::Named {
                    name: a,
                    kind: crate::ast::BinderKind::Implicit,
                    ty: g.universe(Level::num(0), at),
                };
                let domain = Bind::Domain {
                    kind: crate::ast::BinderKind::Explicit,
                    ty: g.local(a, at),
                    marker: at,
                };
                let cod = g.local(a, at);
                Ok(g.pi(vec![implicit, domain], cod, at))
            }
            "const" => {
                let body = self.term()?;
                let at = Span::new(start, self.at);
                let binds = ["a", "b", "c"].map(|hint| {
                    LamBind::Name(
                        self.cx
                            .generated(&nm(hint), at)
                            .expect("a name, at a place"),
                    )
                });
                Ok(self.cx.group().lam(binds.into(), body, at))
            }
            _ => match word.parse::<u32>() {
                Ok(n) => {
                    let mut e = self.global("zero", at)?;
                    for _ in 0..n * self.factor {
                        let suc = self.global("suc", at)?;
                        e = self.cx.group().app(suc, Argument::Explicit(e), at);
                    }
                    Ok(e)
                }
                Err(_) => Err(Refusal::new(at, format!("the toy cannot read `{word}`"))),
            },
        }
    }

    fn whole(&mut self) -> Result<Node, Refusal> {
        let e = self.sum()?;
        self.skip();
        match self.at == self.end {
            true => Ok(e),
            false => Err(Refusal::new(
                Span::new(self.at, self.end),
                "the toy expected the end of the body",
            )),
        }
    }
}

impl Plugin for Toy {
    fn root(&self) -> &str {
        "Sample"
    }

    fn describe(&self) -> String {
        "the toy of antt's tests, version 1".into()
    }

    fn children(&self, name: &str) -> Option<Vec<crate::session::Child>> {
        Some(crate::session::Child::among(TOYS_MODULES, name))
    }
    fn module(&self, name: &str) -> Result<PluginModule, String> {
        let Some((_, syntax)) = toys_module(name) else {
            return Err(format!("the toy has no module `{name}`"));
        };
        Ok(PluginModule {
            built: None,
            syntax: syntax.iter().map(|s| s.to_string()).collect(),
            identity: match self.honest {
                true => format!("scale {}", self.scale),
                false => String::new(),
            },
            keeps_its_imports: false,
        })
    }

    /// The body of `⌜◌⌝` is antt's own text, so a delimiter in a comment of antt's there does not count.
    fn extent(
        &self,
        at: &crate::plugin::Opening<'_>,
        cx: &mut crate::plugin::LexScope<'_>,
    ) -> Result<usize, Refusal> {
        match at.export {
            "⌜◌⌝" => cx.pair_in_antt(),
            _ => cx.pair(),
        }
    }

    fn build(&self, at: &Bracket<'_>, cx: &mut Scope<'_, '_, '_>) -> Result<Node, Refusal> {
        let depth = self.depth.get() + 1;
        self.depth.set(depth);
        let (calls, deepest) = self.calls.get();
        self.calls.set((calls + 1, deepest.max(depth)));
        self.files.borrow_mut().push(at.file.map(str::to_string));
        let built = match at.export {
            "⌜◌⌝" => self.quoted(at, cx),
            // (the export's own name, whatever it was renamed to)
            // (no borrow is held across `read`, which may come back here)
            "⟦◌⟧" if !self.hoisting.get() => self.read(at, at.body, cx),
            "calc {◌}" | "sum [◌]" | "tot ⟪◌⟫" => self.read(at, at.body, cx),
            "⟦◌⟧" => {
                let opener = Span::new(at.whole.start as usize, at.body.start as usize);
                (cx.var(&nm(opener.text(at.src)), opener))
                    .map_err(|e| Refusal::new(e.at, e.why))
                    .map(|x| {
                        cx.group().hoist(x, at.body);
                        cx.group().local(x, at.whole)
                    })
            }
            other => panic!("the toy exports no `{other}`"),
        };
        self.depth.set(depth - 1);
        built
    }

    fn format(&self, at: &Bracket<'_>, cx: &mut FmtScope<'_>) -> Result<String, Refusal> {
        let place = cx.place();
        match (at.export, at.text()) {
            (_, "unbalanced") => Ok("⟦".into()),
            (_, "closes") => Ok("1⟧ 2".into()),
            (_, "unseen") => Ok("1\u{200b}".into()),
            (_, "astray") => cx.term(Span::new(at.src.len() + 5, at.src.len() + 9), place),
            ("⌜◌⌝", _) => Ok(format!(
                " {} ",
                cx.term(
                    at.body,
                    Place {
                        column: place.column + 1,
                        ..place
                    }
                )?
            )),
            _ => lay_out(at.src, at.body, place.column, cx),
        }
    }
}

const TOYS_MODULES: [&str; 13] = [
    "Sample.Nat",
    "Sample.Arith",
    "Sample.Pair",
    "Sample.Pair.Below",
    "Sample.Labels",
    "Sample.Twice",
    "Sample.Skeleton",
    "Sample.Broken",
    "Sample.Wild",
    "Sample.Misshapen",
    "Sample.Ordinary",
    "Sample.Named",
    "Sample.Calcs",
];

/// The resolver that stands behind this file's plug-ins: `files`, and the texts of the modules that the plug-ins have and do not
/// build. (A plug-in is asked first, so a text here for a name that the plug-in in hand does not have, or builds, is never read.)
pub(super) fn behind(mut files: Map<String, String>) -> Box<MemoryModules> {
    const C: &str = "from Sample.Nat use ℕ, zero\n\nabbrev pub c : ℕ\nc = zero\n";
    let toys = TOYS_MODULES.map(|name| (name, toys_module(name).expect("the toy's").0));
    let others = [
        // (of `Sees`, which answers for every name)
        ("Sample", ""),
        ("Sample.S", ""),
        // (of `Reaching`)
        ("Sample.P", "from M use A\n\nabbrev pub T : Type 0\nT = A\n"),
        // (of `Filler`)
        ("Sample.R.B", C),
        (
            "Sample.P.c.X",
            "from Sample.Nat use ℕ, zero\n\nabbrev pub d : ℕ\nd = zero\n",
        ),
        ("Sample.Logic", LOGIC),
        ("Sample.Rec", REC),
    ];
    for (name, text) in toys.into_iter().chain(others) {
        if !files.contains_key(name) {
            files.insert(name.to_string(), text.to_string());
        }
    }
    Box::new(MemoryModules(files))
}

/// `Sample.Rec`, of `Filler`.
const REC: &str =
    "from Sample.Nat use ℕ\n\npub record R : Type 0 where\n  pub f : ℕ\n  pub g : ℕ\n";

/// The module `name` of the toy, which builds none: its text, which the resolver behind the toy has ([`behind`]), and its syntax.
fn toys_module(name: &str) -> Option<(&'static str, &'static [&'static str])> {
    Some(match name {
        "Sample.Nat" => (NAT, &[]),
        "Sample.Arith" => (ARITH, &["⟦◌⟧", "⌜◌⌝", "calc {◌}", "sum [◌]", "tot ⟪◌⟫"]),
        "Sample.Pair" => (PAIR, &[]),
        // (a module below another of the toy's)
        "Sample.Pair.Below" => ("abbrev pub low : Type 1\nlow = Type 0\n", &[]),
        "Sample.Labels" => ("use Sample.Nat\nuse Sample.Pair\n", &["⟦◌⟧"]),
        "Sample.Twice" => ("use Sample.Nat\n", &["⟦◌⟧"]),
        "Sample.Skeleton" => (SKELETON, &[]),
        "Sample.Broken" => (BROKEN, &[]),
        "Sample.Wild" => (WILD, &[]),
        "Sample.Misshapen" => ("", &["copy_in"]),
        // (an ordinary operator spelled as the others' syntax is)
        "Sample.Ordinary" => (
            "from Sample.Nat use ℕ, suc\n\nabbrev pub ⟦◌⟧ : ℕ → ℕ\n⟦ n ⟧ = suc n\n",
            &[],
        ),
        // (a definition and a field that are called like the word of `Sample.Arith`'s `calc {◌}`)
        "Sample.Calcs" => (
            "from Sample.Nat use ℕ, zero\n\nabbrev pub calc : ℕ\ncalc = zero\n\npub record R : Type 0 where\n  pub calc : ℕ\n",
            &[],
        ),
        // (a binder that is called so)
        "Sample.Named" => (
            "from Sample.Nat use ℕ, zero\n\npub data At : ℕ → Type 0 where\n  at : At zero\n\npub takes : (calc : ℕ) → At calc → ℕ\ntakes n x = n\n",
            &[],
        ),
        _ => return None,
    })
}

/// The toy's layout: one space around `+`, `=` and the words, none inside brackets, and the antt in
/// `{…}` and `⌜…⌝` as antt lays it out.
fn lay_out(src: &str, body: Span, column: usize, cx: &mut FmtScope<'_>) -> Result<String, Refusal> {
    let (mut at, end) = (body.start as usize, body.end as usize);
    let mut out = String::new();
    let indent = cx.place().indent;
    while at < end {
        let rest = &src[at..end];
        let c = rest.chars().next().expect("not at the end");
        let pair = [("{", "}"), ("⌜", "⌝"), ("⟦", "⟧")]
            .into_iter()
            .find(|p| rest.starts_with(p.0));
        if c == ' ' || c == '\n' {
            at += 1;
            continue;
        }
        let tight = out.is_empty() || out.ends_with(['(', '⟦']) || c == ')';
        if !tight {
            out.push(' ');
        }
        if let Some((open, close)) = pair {
            let from = at + open.len();
            let to = body_end(&src[..end], from, open, close)
                .ok_or_else(|| Refusal::new(Span::new(at, from), "not closed"))?;
            out.push_str(open);
            let place = Place {
                column: column + out.chars().count(),
                indent,
            };
            out.push_str(&match open {
                "⟦" => lay_out(src, Span::new(from, to), place.column, cx)?,
                _ => cx.term(Span::new(from, to), place)?,
            });
            out.push_str(close);
            at = to + close.len();
        } else if matches!(c, '+' | '=' | '(' | ')') {
            out.push(c);
            at += 1;
        } else {
            let word = &rest[..rest
                .find([' ', '\n', '+', '=', '(', ')'])
                .unwrap_or(rest.len())];
            out.push_str(word);
            at += word.len();
        }
    }
    Ok(out)
}

impl Toy {
    /// The toy's reading of the stretch `body`.
    fn read(
        &self,
        at: &Bracket<'_>,
        body: Span,
        cx: &mut Scope<'_, '_, '_>,
    ) -> Result<Node, Refusal> {
        Reader {
            src: at.src,
            at: body.start as usize,
            end: body.end as usize,
            factor: self.scale * if at.module == "Sample.Twice" { 2 } else { 1 },
            bound: Vec::new(),
            cx,
        }
        .whole()
    }

    /// `⌜ antt ⌝`: the term, with each `⟦…⟧` in it bound here by a `let`.
    fn quoted(&self, at: &Bracket<'_>, cx: &mut Scope<'_, '_, '_>) -> Result<Node, Refusal> {
        // (what a use around this one has hoisted is for that one to bind)
        let outer = (self.hoisting.replace(true), cx.group().hoisted());
        let term = cx.term(at.body);
        self.hoisting.set(false);
        let hoisted = cx.group().hoisted();
        let mut term = term;
        for (x, body) in hoisted.into_iter().rev() {
            let (val, inner) = (self.read(at, body, cx), term);
            term = val.and_then(|val| {
                let parts = Let {
                    pat: LetBind::Name(x),
                    ty: None,
                    value: val,
                    body: inner?,
                };
                Ok(cx.group().let_(parts, at.whole))
            });
        }
        self.hoisting.set(outer.0);
        for (x, body) in outer.1 {
            cx.group().hoist(x, body);
        }
        term
    }
}

/// A check's outcome, with the normal form of each definition that the file had admitted (computed
/// on the check's own thread) and the toy's count of calls.
struct Ran {
    checked: Checked,
    values: Map<String, String>,
    calls: (u32, u32),
}

impl std::ops::Deref for Ran {
    type Target = Checked;
    fn deref(&self) -> &Checked {
        &self.checked
    }
}

/// `entry` checked beside the library modules `files`, with `toy` registered.
fn run_with(toy: fn() -> Toy, files: &[(&str, &str)], entry: &str) -> Ran {
    let map: Map<String, String> = (files.iter())
        .map(|(n, s)| (n.to_string(), s.to_string()))
        .collect();
    let entry = entry.to_string();
    super::with_large_stack(move |stack| {
        let toy = Arc::new(toy());
        let plugins = Plugins::new(vec![Arc::clone(&toy) as Arc<dyn Plugin>]).expect("one toy");
        let mut resolve = WithPlugins::new(behind(map), plugins).expect("each root is a library");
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
        Ran {
            checked,
            values,
            calls: toy.calls.get(),
        }
    })
}

fn run(entry: &str) -> Ran {
    run_with(|| Toy::new(1), &[], entry)
}

/// Every declaration admitted, nothing stopped.
#[track_caller]
fn all_admitted(c: &Checked) {
    assert!(c.stopped.is_none(), "stopped: {:?}", c.stopped);
    for m in &c.modules {
        assert!(
            m.accepted(),
            "module {}: {:?} {:?}",
            m.name,
            m.stopped,
            m.decls
        );
    }
    for d in &c.decls {
        assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
    }
}

/// `n` as the kernel prints it.
fn numeral(n: u32) -> String {
    numeral_as(n, "Sample.Nat.suc", "Sample.Nat.zero")
}

/// `n` with its two constructors written `suc` and `zero`: a file's normal form writes by its own name alone each that the
/// file's header brings.
fn numeral_as(n: u32, suc: &str, zero: &str) -> String {
    let mut s = zero.to_string();
    for _ in 0..n {
        s = format!("{suc} ({s})");
    }
    // (the innermost argument is a name, which takes no parentheses)
    s.replace(&format!("({zero})"), zero)
}

#[track_caller]
fn value(c: &Ran, name: &str) -> String {
    (c.values.get(name).cloned()).unwrap_or_else(|| panic!("`{name}` has no value"))
}

#[track_caller]
fn the_error<'c>(c: &'c Checked, decl: &str) -> &'c crate::elab::error::ElabError {
    let d = (c.decls.iter().find(|d| d.name == decl))
        .unwrap_or_else(|| panic!("no {decl}: {:?} {:?}", c.stopped, c.decls));
    (d.errors.first()).unwrap_or_else(|| panic!("{decl} has no error: {d:?}"))
}

/// A term in a use of syntax has the names that the `*` of a record's `open` line brings, and a path there is still a path.
#[test]
fn a_use_of_syntax_below_an_opened_field() {
    all_admitted(&run(
        "from Sample.Nat use ℕ, zero, suc, ◌+◌\nfrom Sample.Arith use syntax ⟦◌⟧\nuse Sample.Arith as A\n\ndata At (n : ℕ) : Type 0 where\n\n\
         record In : Type 0 where\n  three : ℕ\n\nrecord P : Type 0 where\n  n : ℕ\n  A : In\n\n\
         record R : Type 0 where\n  p : P\n  open p use *\n  x : At ⟦{n} + {A.three}⟧\n\n\
         read : (r : R) → At (r.n + suc (suc (suc zero)))\nread r = r.x\n",
    ));
}

/// A projection that touches the closer of a use of syntax is of the use's term, and binds tighter than application.
#[test]
fn a_use_of_syntax_takes_a_projection() {
    let head = "from Sample.Nat use suc, zero, ℕ, ◌+◌\nfrom Sample.Pair use Pair, both\nfrom Sample.Arith use syntax ⟦◌⟧, syntax ⌜◌⌝, syntax calc {◌}\n\n\
                abbrev t : Pair × ℕ\nt = (both, zero)\n\n";
    let text = format!(
        "{head}abbrev a : ℕ\na = suc ⟦{{both}}⟧.second\n\nabbrev b : ℕ\nb = suc (⟦{{both}}⟧).second\n\n\
         abbrev c : ℕ\nc = ⌜ t ⌝.0.second + ⟦1⟧\n\nabbrev d : ℕ\nd = suc calc {{{{both}}}}.second\n"
    );
    let ran = run(&text);
    all_admitted(&ran);
    assert_eq!(value(&ran, "a"), value(&ran, "b"));
    assert_eq!(value(&ran, "a"), value(&ran, "c"));
    assert_eq!(value(&ran, "a"), value(&ran, "d"));
    assert_eq!(fmt(&text), text);
    let spaced = run(&format!("{head}abbrev a : ℕ\na = ⟦{{both}}⟧ .second\n"));
    let why = spaced.stopped.as_ref().map(|e| e.words().into_owned());
    assert!(
        (why.as_ref()).is_some_and(|why| why.contains("with no space before the dot")),
        "{why:?}"
    );
}

// ------------------------------------------------------------------------ what needs no plug-in

#[test]
fn what_can_name_syntax() {
    assert_eq!(delimiters("⟦◌⟧"), Some(("⟦", "⟧")));
    assert_eq!(delimiters("⟪◌⟫"), Some(("⟪", "⟫")));
    assert_eq!(delimiters("<|◌|>"), Some(("<|", "|>")));
    for no in [
        "copy_in",
        "◌⟧",
        "⟦◌",
        "⟦◌⟧◌",
        "◌^⟦◌⟧",
        "⟦⟧",
        "⟦◌⟦",
        "⟦◌⟦|",
        "⟦|◌⟦",
        "[◌]",
        "?◌!",
        "--◌!",
        "a◌⟧",
        "⟦◌1",
    ] {
        assert_eq!(delimiters(no), None, "{no}");
    }
}

#[test]
fn a_body_ends_at_the_matching_closer_whatever_stands_between() {
    fn end(s: &str) -> Option<&str> {
        body_end(s, 0, "⟦", "⟧").map(|k| &s[..k])
    }
    assert_eq!(end("len⟧ x"), Some("len"));
    assert_eq!(end("⟧"), Some(""));
    assert_eq!(end("a ⟦b ⟦c⟧⟧ d⟧ e⟧"), Some("a ⟦b ⟦c⟧⟧ d"));
    // blind to strings and comments of either language: rule (c)
    assert_eq!(end("\"⟧\" + 1⟧"), Some("\""));
    assert_eq!(end("-- ⟧\n1⟧"), Some("-- "));
    assert_eq!(end("{- ⟦ -} 1⟧"), None);
    assert_eq!(end("no closer"), None);
    assert_eq!(body_end("a { b } c } d", 0, "{", "}"), Some(10));
}

/// The same texts, and more, by the count that a host is given for antt's own rule.
#[test]
fn a_body_ends_at_the_matching_closer_outside_comments_and_quoted_texts() {
    fn end(s: &str) -> Result<Option<&str>, usize> {
        Ok(pair_end(s, 0, "⟦", "⟧")?.map(|k| &s[..k]))
    }
    // where nothing is passed over, as `body_end`
    for s in ["len⟧ x", "⟧", "a ⟦b ⟦c⟧⟧ d⟧ e⟧", "no closer", ""] {
        assert_eq!(
            pair_end(s, 0, "⟦", "⟧"),
            Ok(body_end(s, 0, "⟦", "⟧")),
            "{s}"
        );
    }
    // a delimiter in a quoted text or in a comment does not count
    assert_eq!(end("\"⟧\" + 1⟧"), Ok(Some("\"⟧\" + 1")));
    assert_eq!(end("\"⟦\" + 1⟧"), Ok(Some("\"⟦\" + 1")));
    assert_eq!(end("\"\\\"⟧\" 1⟧"), Ok(Some("\"\\\"⟧\" 1")));
    assert_eq!(end("-- ⟧\n1⟧"), Ok(Some("-- ⟧\n1")));
    assert_eq!(end("{- ⟦ {- ⟧ -} -} 1⟧"), Ok(Some("{- ⟦ {- ⟧ -} -} 1")));
    assert_eq!(end("-- ⟧"), Ok(None));
    // what the rule takes for neither: a `"` that its line does not close, and dashes that go on with a name
    assert_eq!(end("\" ⟧ \n\""), Ok(Some("\" ")));
    assert_eq!(end("a-- ⟧"), Ok(Some("a-- ")));
    // in a quoted text nothing begins a comment, and in a comment nothing begins a quoted text
    assert_eq!(end("\"--\" ⟧"), Ok(Some("\"--\" ")));
    assert_eq!(end("\"{-\" ⟧"), Ok(Some("\"{-\" ")));
    assert_eq!(end("-- \"\n⟧\""), Ok(Some("-- \"\n")));
    // a `{-` that nothing closes, by its place; one that stands behind the closer is not met
    assert_eq!(end("ab {- ⟧"), Err(3));
    assert_eq!(end("⟧ {-"), Ok(Some("")));
    // from a place within the text, and with a host's own pair, of which `{` also begins `{-`
    let s = "requires { a \"}\" { b } -- }\n {- } -} c } d";
    let from = s.find('{').unwrap() + 1;
    assert_eq!(pair_end(s, from, "{", "}"), Ok(Some(s.len() - 3)));
    assert_eq!(body_end(s, from, "{", "}"), Some(s.find('}').unwrap()));
    // the closer is tried before the opener
    assert_eq!(pair_end("| a |", 1, "|", "|"), Ok(Some(4)));
    assert_eq!(pair_end("{ b'}' }", 1, "{", "}"), Ok(Some(7)));
}

/// The blind count is the one by which the lexer ends a use of imported syntax whose plug-in leaves `extent` alone.
#[test]
fn the_public_count_is_the_one_behind_the_lexers() {
    let head = "from Rattle.b use syntax ⟦◌⟧\nx = ⟦";
    for body in ["len", "a ⟦b⟧ c", "\" 1", " -- 1", "-- ", "{- 1", "\"--\" 1"] {
        let src = format!("{head}{body}⟧\n");
        let uses =
            crate::plugin::uses_in_file(&src).unwrap_or_else(|e| panic!("{}", e.render(&src)));
        let [one] = &uses[..] else {
            panic!("one use: {uses:?}")
        };
        let end = body_end(&src, one.body.start as usize, "⟦", "⟧");
        assert_eq!(end, Some(one.body.end as usize), "{body}");
        assert_eq!(&src[one.body.start as usize..one.body.end as usize], body);
    }
}

fn kinds(src: &str) -> Vec<(TokKind, &str)> {
    let toks = lex(src).unwrap_or_else(|e| panic!("{}", e.render(src)));
    (toks.toks.iter())
        .filter(|t| t.kind != TokKind::Eof)
        .map(|t| (t.kind, t.span.text(src)))
        .collect()
}

/// A file that imports no syntax lexes as ever: `⟦len⟧` is a name, and so are the parts of
/// `◌^⟦◌⟧`. So does one that imports `⟦◌⟧` with no marker: then it is an operator.
#[test]
fn without_a_syntax_import_the_delimiters_are_name_characters() {
    use TokKind::Name;
    assert_eq!(
        kinds("⟦len⟧ x ^⟦ n ⟧ ⟦ y ⟧"),
        [
            (Name, "⟦len⟧"),
            (Name, "x"),
            (Name, "^⟦"),
            (Name, "n"),
            (Name, "⟧"),
            (Name, "⟦"),
            (Name, "y"),
            (Name, "⟧")
        ]
    );
    for header in [
        // (unmarked, it is an operator's name, whatever the module)
        "from Quot use ⟦◌⟧\n",
        "from Sample.Ordinary use ⟦◌⟧\n",
        "from Sample.Arith use three, copy_in\n",
        "use Sample.Arith\n",
        "use Sample.Arith as A\n",
        // (alone, `syntax` is a name like any other)
        "from M use syntax\n",
        "from M use syntax, ⟦◌⟧\n",
        "from M use syntax as ⟦◌⟧\n",
    ] {
        let src = format!("{header}x = ⟦len⟧");
        assert!(lex(&src).expect("lexes").syntax.is_empty(), "{header}");
        assert_eq!(kinds(&src).last(), Some(&(Name, "⟦len⟧")), "{header}");
        assert!(
            crate::parse_file(&src, antt_terms::StackBudget::UNLIMITED).is_ok(),
            "{header}"
        );
    }
}

#[test]
fn after_the_header_an_imported_pair_encloses_raw_text() {
    use TokKind::{Name, SyntaxBody as Body, SyntaxClose as Close, SyntaxOpen as Open};
    let src = "from Sample.Arith use syntax ⟦◌⟧, three\nx = f ⟦len⟧ (⟦ *src (\" ⟧)≤n ⟦⟧ ⟦a ⟦b⟧ c⟧";
    let toks = kinds(src);
    let after = toks.iter().position(|t| t.1 == "f").expect("f");
    assert_eq!(
        toks[after..],
        [
            (Name, "f"),
            (Open, "⟦"),
            (Body, "len"),
            (Close, "⟧"),
            (TokKind::LParen, "("),
            (Open, "⟦"),
            (Body, " *src (\" "),
            (Close, "⟧"),
            (TokKind::RParen, ")"),
            (Name, "≤n"),
            (Open, "⟦"),
            (Body, ""),
            (Close, "⟧"),
            (Open, "⟦"),
            (Body, "a ⟦b⟧ c"),
            (Close, "⟧"),
        ]
    );
    // in the header itself the export's name is a name
    assert!(toks[..after].contains(&(Name, "⟦◌⟧")));
}

/// A quoted text is one token, so an opener or a closer in it is the text's. A body is raw text, so a quote in it is
/// the body's, and encloses nothing: not a closer in the body, where the use ends by the pair, and not what follows the body.
#[test]
fn a_quoted_text_and_imported_syntax_leave_each_other_alone() {
    use TokKind::{Name, SyntaxBody as Body, SyntaxClose as Close, SyntaxOpen as Open, Text};
    let src = "from Sample.Arith use syntax ⟦◌⟧\nx = f \"⟦\" \"a ⟧ b\" ⟦ \" ⟧ \"⟦⟧\" ⟦ \"a\" ⟧";
    let toks = kinds(src);
    let after = toks.iter().position(|t| t.1 == "f").expect("f");
    assert_eq!(
        toks[after..],
        [
            (Name, "f"),
            (Text, "\"⟦\""),
            (Text, "\"a ⟧ b\""),
            (Open, "⟦"),
            (Body, " \" "),
            (Close, "⟧"),
            (Text, "\"⟦⟧\""),
            (Open, "⟦"),
            (Body, " \"a\" "),
            (Close, "⟧"),
        ]
    );
}

/// An opener is seen only where a token starts, and a closer with nothing open is a name: so the
/// operator `◌^⟦◌⟧` works beside an imported `⟦◌⟧`.
#[test]
fn an_operator_that_holds_the_delimiters_still_lexes() {
    use TokKind::{Name, SyntaxBody as Body, SyntaxClose as Close, SyntaxOpen as Open};
    let src = "from Sample.Arith use syntax ⟦◌⟧\ny = x ^⟦ ⟦2⟧ ⟧ f⟦x⟧ ◌^⟦◌⟧";
    let toks = kinds(src);
    let after = toks.iter().position(|t| t.1 == "x").expect("x");
    assert_eq!(
        toks[after..],
        [
            (Name, "x"),
            (Name, "^⟦"),
            (Open, "⟦"),
            (Body, "2"),
            (Close, "⟧"),
            (Name, "⟧"),
            (Name, "f⟦x⟧"),
            (Name, "◌^⟦◌⟧"),
        ]
    );
}

#[test]
fn a_rename_picks_other_delimiters_and_leaves_the_exports_own_alone() {
    use TokKind::{Name, SyntaxBody as Body, SyntaxClose as Close, SyntaxOpen as Open};
    let src = "from Sample.Arith use syntax ⟦◌⟧ as ⟪◌⟫\ny = ⟪1⟫ ⟦1⟧";
    let toks = kinds(src);
    assert_eq!(
        toks[toks.len() - 4..],
        [(Open, "⟪"), (Body, "1"), (Close, "⟫"), (Name, "⟦1⟧")]
    );
}

#[test]
fn what_the_lexer_refuses() {
    let refused = |src: &str| lex(src).expect_err(src).render(src);
    let e = refused("from Sample.Arith use syntax ⟦◌⟧\nx = ⟦ 1 + ⟦2⟧");
    assert!(
        e.starts_with("2:5: Parse: this `⟦` is not closed by a `⟧`"),
        "{e}"
    );
    let src = "from Sample.Arith use syntax ⟦◌⟧\nx = ⟦ 1 + ⟦2⟧";
    let wanted: serde_json::Value = serde_json::from_str(
        r#"{"code":"use-of-a-syntax-not-closed","counted":{"form":"wherever-they-stand"},"syntax":{"close":"⟧","export":"⟦◌⟧","module":"Sample.Arith","open":"⟦","word":null}}"#,
    )
    .expect("it is JSON");
    assert_eq!(
        super::matter_syntax::of_a_syntax_error(&lex(src).expect_err(src), src),
        wanted
    );
    super::matter_syntax::says(
        &lex(src).expect_err(src),
        "this `⟦` is not closed by a `⟧`: it opens imported syntax here, whose body is the raw text up to the matching `⟧`, every `⟦` and `⟧` counted wherever it stands",
    );
    let e = refused("from Sample.Arith use syntax ⟦◌⟧ as quote\n");
    assert!(
        e.starts_with(
            "1:37: Parse: `quote` cannot name syntax: syntax is named by two delimiters around one `◌`"
        ),
        "{e}"
    );
    let e = refused("from Sample.Arith use syntax copy_in\n");
    assert!(
        e.starts_with("1:30: Parse: `copy_in` cannot name syntax"),
        "{e}"
    );
    let e = refused("from Sample.Arith use syntax ⟦◌⟧\nfrom Sample.Twice use syntax ⟦◌⟧\n");
    assert!(e.starts_with("2:30: Parse: `⟦` already opens the syntax imported at 1:30; import this one under another pair"), "{e}");
    // a body is held to what a comment is held to: no tab, nothing invisible
    let e = refused("from Sample.Arith use syntax ⟦◌⟧\nx = ⟦1\t⟧");
    assert!(e.starts_with("2:7: Parse:"), "{e}");
}

/// The import graph is built from the header, read by itself before a text is parsed. The
/// word `use` in a body is no token.
#[test]
fn the_word_use_in_a_body_is_no_line_of_the_header() {
    let src = "from Sample.Arith use syntax ⟦◌⟧\n\na = ⟦ use Nothing ⟧\n\nb = ⟦\nuse Nothing\n⟧\n";
    let (scanned, parsed) =
        crate::session::header_scanned_and_parsed(src, antt_terms::StackBudget::UNLIMITED);
    let paths: Vec<&str> = scanned.paths.iter().map(|p| p.whole.as_str()).collect();
    assert_eq!(paths, ["Sample.Arith.⟦◌⟧"]);
    assert_eq!(Some(scanned), parsed);
}

/// A body may run over lines that stand anywhere, the closer too, and what follows the closer on its
/// line goes on with the declaration.
#[test]
fn a_body_of_several_lines_is_no_layout() {
    let src = "from Sample.Arith use syntax ⟦◌⟧\nfrom Sample.Nat use ℕ, ◌+◌\n\nabbrev pub x : ℕ\nx = ⟦ 1 +\n2\n⟧ + ⟦3⟧\n\nabbrev pub y : ℕ\ny = x\n";
    let c = run(src);
    all_admitted(&c);
    assert_eq!(value(&c, "x"), numeral(6));
}

/// A front end that must know every body before the first is built asks the lexer, which is what
/// decides what a use is: the outermost uses, in order, each with the module and the export's own
/// name. No plug-in is registered here.
#[test]
fn the_uses_of_syntax_are_listed_by_the_lexer_alone() {
    use crate::plugin::{uses_in_file, uses_in_term};
    let src = "\
from Rattle.a use syntax ⟦◌⟧ as ⟪◌⟫, f
from Rattle.b use syntax ⟦◌⟧
x = f ⟪p ⟪q⟫ ⟦r⟫ ⟦⟧ -- ⟦no⟧
y = ◌^⟦◌⟧ ⟦ {⟪s⟫}
  ⟧
";
    let listed = |uses: Vec<crate::plugin::Use>| -> Vec<(String, String, String, String)> {
        (uses.into_iter())
            .map(|u| {
                let (whole, body) = (u.whole.text(src).into(), u.body.text(src).into());
                (u.module, u.export, whole, body)
            })
            .collect()
    };
    let row =
        |m: &str, whole: &str, body: &str| (m.into(), "⟦◌⟧".into(), whole.into(), body.into());
    assert_eq!(
        listed(uses_in_file(src).expect("lexes")),
        [
            row("Rattle.a", "⟪p ⟪q⟫ ⟦r⟫", "p ⟪q⟫ ⟦r"),
            row("Rattle.b", "⟦⟧", ""),
            row("Rattle.b", "⟦ {⟪s⟫}\n  ⟧", " {⟪s⟫}\n  "),
        ]
    );
    assert_eq!(uses_in_file("x = ⟦y⟧\n"), Ok(Vec::new()));
    // (the module's name is given as it is spelled, however it is written)
    for path in ["Rattle.package.Met", "Rattle.«package».Met"] {
        let uses = uses_in_file(&format!("from {path} use syntax ⟦◌⟧\nx = ⟦y⟧\n")).expect("lexes");
        assert_eq!(uses[0].module, "Rattle.package.Met", "{path}");
    }
    assert!(uses_in_file("from Rattle.b use syntax ⟦◌⟧\nx = ⟦y\n").is_err());

    // a term of a text that is no file of antt's: here the inside of the last body's braces
    let syntax = lex(src).expect("lexes").syntax;
    let open = src.rfind('{').unwrap() + 1;
    let at = Span::new(open, body_end(src, open, "{", "}").unwrap());
    assert_eq!(
        uses_in_term(src, at, &syntax).map(listed),
        Ok(vec![row("Rattle.a", "⟪s⟫", "s")])
    );
    assert_eq!(uses_in_term(src, at, &[]).map(listed), Ok(Vec::new()));
    let outside = Span::new(0, src.len() + 1);
    assert!(
        uses_in_term(src, outside, &syntax)
            .is_err_and(|r| r.message.to_string().contains("not a range of the text"))
    );
}

// ------------------------------------------------------------------------------- the formatter

fn toys() -> Plugins {
    Plugins::new(vec![Arc::new(Toy::new(1))]).expect("one toy")
}

fn fmt(src: &str) -> String {
    crate::fmt::format_with(src, antt_terms::StackBudget::UNLIMITED, &toys())
        .unwrap_or_else(|e| e.render(src))
}

/// A body is laid out by its plug-in, the antt inside it by antt, the bodies inside that by the
/// plug-in again. Formatting again changes nothing, and neither does it change a verdict or a value.
#[test]
fn a_body_is_formatted_by_its_plugin_and_the_antt_in_it_by_antt() {
    let src = "\
from   Sample.Nat  use ℕ,suc,◌+◌
from Sample.Arith use syntax   ⟦◌⟧,three, syntax ⌜◌⌝
abbrev pub a :   ℕ
a = suc   ⟦1+2   +( 3 )⟧   + (⟦  1 ⟧)
abbrev pub b : ℕ → ℕ
b n = ⟦1+{  suc   ( ⟦2+{n   +  n}⟧ )  }  + ⟦ 1+1 ⟧⟧
abbrev pub c : ℕ
c = ⌜suc   ⟦1+1⟧⌝
abbrev pub d : ℕ
d = ⟦ let   x=1 in
  x+x ⟧
";
    let out = "\
from Sample.Nat use suc, ℕ, ◌+◌
from Sample.Arith use syntax ⟦◌⟧, three, syntax ⌜◌⌝

abbrev pub a : ℕ
a = suc ⟦1 + 2 + (3)⟧ + ⟦1⟧

abbrev pub b : ℕ → ℕ
b n = ⟦1 + {suc (⟦2 + {n + n}⟧)} + ⟦1 + 1⟧⟧

abbrev pub c : ℕ
c = ⌜ suc ⟦1 + 1⟧ ⌝

abbrev pub d : ℕ
d = ⟦let x = 1 in x + x⟧
";
    assert_eq!(fmt(src), out);
    assert_eq!(fmt(out), out, "idempotent");
    let (before, after) = (run(src), run(out));
    all_admitted(&before);
    all_admitted(&after);
    for name in ["a", "c", "d"] {
        assert_eq!(value(&before, name), value(&after, name), "{name}");
    }
}

/// The plug-in is told where the body will stand in the OUTPUT, and antt lays a term of several
/// lines out by the indentation it is told.
#[test]
fn a_formatter_is_told_where_it_stands() {
    struct Tells;
    impl Plugin for Tells {
        fn root(&self) -> &str {
            "Sample"
        }
        fn describe(&self) -> String {
            "a plug-in that says where it stands".into()
        }
        fn module(&self, _: &str) -> Result<PluginModule, String> {
            unreachable!("the formatter asks for no module")
        }
        fn build(&self, _: &Bracket<'_>, _: &mut Scope<'_, '_, '_>) -> Result<Node, Refusal> {
            unreachable!("the formatter builds nothing")
        }
        fn format(&self, at: &Bracket<'_>, cx: &mut FmtScope<'_>) -> Result<String, Refusal> {
            assert_eq!((at.module, at.export, at.file), ("Sample.M", "⟦◌⟧", None));
            let Place { column, indent } = cx.place();
            Ok(match at.text().trim() {
                "" => format!("{column},{indent}"),
                _ => cx.term(at.body, cx.place())?,
            })
        }
    }
    let plugins = Plugins::new(vec![Arc::new(Tells)]).expect("one");
    let src = "from Sample.M use syntax ⟦◌⟧ as ⟪◌⟫\nf   =   g    ⟪⟫\n  where\n     h = k -- c\n            ⟪ ⟫ ⟪f -- d\n x⟫\n";
    let out = "from Sample.M use syntax ⟦◌⟧ as ⟪◌⟫\n\nf = g ⟪7,0⟫\n  where\n    h =\n        k  -- c\n          ⟪11,10⟫\n          ⟪f  -- d\n              x⟫\n";
    let unlimited = antt_terms::StackBudget::UNLIMITED;
    assert_eq!(
        crate::fmt::format_with(src, unlimited, &plugins).as_deref(),
        Ok(out)
    );
}

/// With no plug-in for a syntax import the formatter refuses, in the checker's words.
#[test]
fn with_no_plugin_the_formatter_refuses() {
    let src = "from Rattle.hello.copy_in use syntax ⟦◌⟧, function\n\nabbrev pub lemma : P ⟦len⟧\n";
    for plugins in [Plugins::default(), toys()] {
        let e = crate::fmt::format_with(src, antt_terms::StackBudget::UNLIMITED, &plugins)
            .expect_err("no plug-in owns `Rattle`");
        assert_eq!(e.span.text(src), "Rattle.hello.copy_in");
        assert_eq!(e.message.finding(), NOT_REGISTERED);
    }
}

#[test]
fn a_formatter_that_breaks_the_body_is_blamed() {
    let e = fmt("from Sample.Arith use syntax ⟦◌⟧\n\na = ⟦unbalanced⟧\n");
    assert!(e.starts_with("3:5: Parse: the plug-in that formats `⟦◌⟧` gave a body that would not be read back as one: read again, it is refused (\"this `⟦` is not closed by a `⟧`"), "{e}");
    assert!(e.contains("a bug in the plug-in"), "{e}");
    // (as data, every field: the three ways in which a body of `⟦◌⟧` is not read back)
    let mut wrong = Vec::new();
    for (k, (word, wanted)) in [
        ("unbalanced", r#"{"code":"plug-in-formats-a-body-that-is-not-read-back","plugin":"the toy of antt's tests, version 1","syntax":{"close":"⟧","export":"⟦◌⟧","module":"Sample.Arith","open":"⟦","word":null},"why":{"form":"refused","saying":{"not_yet_data":"what-was-said-of-a-use-of-a-syntax"}}}"#),
        ("closes", r#"{"code":"plug-in-formats-a-body-that-is-not-read-back","plugin":"the toy of antt's tests, version 1","syntax":{"close":"⟧","export":"⟦◌⟧","module":"Sample.Arith","open":"⟦","word":null},"why":{"after":1,"form":"ends-early","of":6}}"#),
        ("unseen", r#"{"code":"plug-in-formats-a-body-that-is-not-read-back","plugin":"the toy of antt's tests, version 1","syntax":{"close":"⟧","export":"⟦◌⟧","module":"Sample.Arith","open":"⟦","word":null},"why":{"code_point":8203,"form":"holds-a-forbidden-character"}}"#),
    ]
    .into_iter()
    .enumerate()
    {
        let src = format!("from Sample.Arith use syntax ⟦◌⟧\n\na = ⟦{word}⟧\n");
        let e = crate::fmt::format_with(&src, antt_terms::StackBudget::UNLIMITED, &toys())
            .expect_err("the toy is blamed");
        assert_eq!(e.span.text(&src), format!("⟦{word}⟧"));
        let found = super::matter_syntax::of_a_syntax_error(&e, &src);
        let wanted: serde_json::Value = serde_json::from_str(wanted).expect(wanted);
        if found != wanted {
            wrong.push(format!(
                "ROW {k} FOUND {found}\nROW {k} SAYS {}",
                e.message.finding()
            ));
        }
        super::matter_syntax::says(&e, ["the plug-in that formats `⟦◌⟧` gave a body that would not be read back as one: read again, it is refused (\"this `⟦` is not closed by a `⟧`: it opens imported syntax here, whose body is the raw text up to the matching `⟧`, every `⟦` and `⟧` counted wherever it stands\"): a bug in the plug-in (the toy of antt's tests, version 1), not in this text", "the plug-in that formats `⟦◌⟧` gave a body that would not be read back as one: read again, it ends at the `⟧` after 1 of its 6 bytes: a bug in the plug-in (the toy of antt's tests, version 1), not in this text", "the plug-in that formats `⟦◌⟧` gave a body that would not be read back as one: it holds the character U+200B: a bug in the plug-in (the toy of antt's tests, version 1), not in this text"][k]);
    }
    assert!(wrong.is_empty(), "\n{}", wrong.join("\n"));
    let e = fmt("from Sample.Arith use syntax ⟦◌⟧\n\na = ⟦1 + {suc )}⟧\n");
    assert!(
        e.starts_with("3:15: Parse:"),
        "an error of the antt inside lands at its place: {e}"
    );
}

/// A use of syntax is an atom to the layout around it: wherever a name can end an item of a list, a
/// use can, and the separator after it is written. Each text is laid out as the same text with a
/// name of the same width in the use's place.
#[test]
fn a_use_is_laid_out_as_a_name_in_its_place_is() {
    let header = "from Sample.Arith use syntax ⟦◌⟧\n\n";
    for body in [
        "p = (⟦1⟧, x)\n",
        "p = (x,⟦1⟧ , ⟦1⟧)\n",
        "p = (⟦1⟧,\n  x,\n ⟦1⟧)\n",
        "r = record { f = ⟦1⟧; g = y }\n",
        "r = record { f = ⟦1⟧ ;\n g = ⟦1⟧ }\n",
        "s = [ φ ↦ ⟦1⟧ | ψ ↦ ⟦1⟧ ]\n",
        "s = [ φ ↦ ⟦1⟧\n | ψ ↦ ⟦1⟧ ]\n",
        "t = (⟦1⟧ -- why\n  , x)\n",
        "u = f ⟦1⟧ (⟦1⟧)   ⟦1⟧\n",
        "data D : Type 0 where\n  c : P ⟦1⟧\n  d : P ⟦1⟧\n",
    ] {
        let (with_uses, with_names) = (format!("{header}{body}"), body.replace("⟦1⟧", "one"));
        assert_eq!(
            fmt(&with_uses).replace("⟦1⟧", "one"),
            fmt(&format!("{header}{with_names}")),
            "{body}"
        );
    }
    assert_eq!(
        fmt(&format!("{header}p = (⟦1⟧, x)\n")),
        format!("{header}p = (⟦1⟧, x)\n")
    );
}

/// The word `syntax` stays with the name that it marks.
#[test]
fn a_marked_item_of_a_list_of_several_lines_is_one_item() {
    let src = "from Sample.Arith use\n  syntax ⟦◌⟧,\n  three, -- c\n  syntax ⌜◌⌝ as <|◌|>\n";
    let out = fmt(src);
    assert_eq!(fmt(&out), out, "{out}");
    let lines: Vec<&str> = out.lines().map(str::trim).collect();
    assert!(
        lines.iter().any(|l| l.starts_with("syntax ⟦◌⟧"))
            && lines.iter().any(|l| l.starts_with("syntax ⌜◌⌝ as <|◌|>")),
        "{out}"
    );
    assert_eq!(
        lex(src).unwrap().syntax.len(),
        lex(&out).unwrap().syntax.len()
    );
}

/// A place that a plug-in's formatter asks antt for and that is none is the plug-in's bug.
#[test]
fn a_formatter_that_asks_for_a_term_past_the_text_is_blamed() {
    let src = "from Sample.Arith use syntax ⟦◌⟧\n\na = ⟦astray⟧\n";
    let e = crate::fmt::format_with(src, antt_terms::StackBudget::UNLIMITED, &toys())
        .expect_err("refused");
    assert_eq!(e.span.text(src), "⟦astray⟧");
    assert!(
        e.message.finding().contains("no place in the text")
            && e.message
                .finding()
                .contains("a bug in the plug-in (the toy of antt's tests, version 1)"),
        "{}",
        e.message.finding()
    );
    let wanted: serde_json::Value = serde_json::from_str(r#"{"code":"plug-in-refuses-to-format-at-no-place","end":66,"plugin":"the toy of antt's tests, version 1","saying":{"not_yet_data":"what-was-said-of-a-use-of-a-syntax"},"start":62,"syntax":{"close":"⟧","export":"⟦◌⟧","module":"Sample.Arith","open":"⟦","word":null}}"#).expect("it is JSON");
    assert_eq!(super::matter_syntax::of_a_syntax_error(&e, src), wanted);
    super::matter_syntax::says(
        &e,
        "the plug-in that formats `⟦◌⟧` refused this at bytes 62..66, which is no place in the text, saying \"bytes 62..66 are not a range of the text that starts and ends between characters, and antt was asked to read a term there\": a bug in the plug-in (the toy of antt's tests, version 1), not in this text",
    );
}

/// The mirror: another front end's formatter has antt lay out a term of its own text.
#[test]
fn antt_formats_a_term_of_another_front_ends_text() {
    use crate::session::entry::GuestScope;
    let src = "fn pre(len) requires {   ⟦len+1⟧   +  suc -- c\n ⟦ 2 ⟧ }";
    let open = src.find('{').unwrap() + 1;
    let at = Span::new(open, body_end(src, open, "{", "}").unwrap());
    let scope = GuestScope {
        uses: super::leaves(&["Sample.Arith.{syntax ⟦◌⟧}"]),
        ..GuestScope::default()
    };
    let place = Place {
        column: 23,
        indent: 2,
    };
    let unlimited = antt_terms::StackBudget::UNLIMITED;
    let out = crate::fmt::format_term(src, at, &scope.syntax(), &toys(), place, unlimited);
    assert_eq!(out.as_deref(), Ok("⟦len + 1⟧ + suc  -- c\n      ⟦2⟧"));
}

/// A plug-in's formatter may put the words of a refusal of [`FmtScope::term`] into what it answers. They name a line of the host's text, and not one counted from the term.
#[test]
fn the_words_of_a_refusal_that_a_formatter_keeps_name_a_line_of_the_hosts_text() {
    use crate::session::entry::GuestScope;
    struct Keeps;
    impl Plugin for Keeps {
        fn root(&self) -> &str {
            "Sample"
        }
        fn describe(&self) -> String {
            "a plug-in that keeps a refusal's words".into()
        }
        fn module(&self, _: &str) -> Result<PluginModule, String> {
            unreachable!("the formatter asks for no module")
        }
        fn build(&self, _: &Bracket<'_>, _: &mut Scope<'_, '_, '_>) -> Result<Node, Refusal> {
            unreachable!("the formatter builds nothing")
        }
        fn format(&self, at: &Bracket<'_>, cx: &mut FmtScope<'_>) -> Result<String, Refusal> {
            Ok(match cx.term(at.body, cx.place()) {
                Ok(laid_out) => laid_out,
                Err(refused) => refused.message.to_string(),
            })
        }
    }
    let plugins = Plugins::new(vec![Arc::new(Keeps)]).expect("one");
    let src = "one\ntwo\nrequires { f ⟦(a⟧ }";
    let open = src.find('{').unwrap() + 1;
    let at = Span::new(open, src.len() - 1);
    let scope = GuestScope {
        uses: super::leaves(&["Sample.M.{syntax ⟦◌⟧}"]),
        ..GuestScope::default()
    };
    let place = Place {
        column: 10,
        indent: 0,
    };
    let unlimited = antt_terms::StackBudget::UNLIMITED;
    let out = crate::fmt::format_term(src, at, &scope.syntax(), &plugins, place, unlimited)
        .map_err(|e| e.message.to_string())
        .expect("the plug-in answers");
    assert!(out.contains("3:15"), "{out}");
}

// ------------------------------------------------------------------------------ the happy path

#[test]
fn a_file_imports_ordinary_names_and_syntax_from_a_plugins_module() {
    let src = "\
from Sample.Nat use ℕ, suc, ◌+◌
use Sample.Arith
from Sample.Arith use syntax ⟦◌⟧, three

abbrev pub a : ℕ
a = ⟦1 + 2⟧

abbrev pub b : ℕ
b = suc ⟦ 2 ⟧ + ⟦(1 + 1) + ⟦1 + ⟦1⟧⟧⟧

abbrev pub same : Id ℕ a three
same = refl

abbrev pub qualified : ℕ
qualified = Arith.three
";
    let c = run(src);
    all_admitted(&c);
    // (the header brings `suc`, and not `zero`)
    let numeral = |n| numeral_as(n, "suc", "Sample.Nat.zero");
    assert_eq!(value(&c, "a"), numeral(3));
    assert_eq!(value(&c, "b"), numeral(7));
    // the plug-in's modules are modules of the session like any other, reported under its root
    let names: Vec<_> = (c.modules.iter())
        .map(|m| (m.name.as_str(), m.library.as_deref()))
        .collect();
    assert_eq!(
        names,
        [
            ("Sample.Nat", Some("Sample")),
            ("Sample.Arith", Some("Sample"))
        ]
    );
}

/// A plug-in's module is found by a path as a file's is:
/// by its whole path with no `use` line, and down from the qualifier of the module above it. The loader fetches it for the name. A term
/// that a front end hands over has only what its lines name, as before.
#[test]
fn a_path_with_no_use_line_reaches_a_plugins_module_in_a_file_and_not_in_a_hosts_term() {
    // beside a line that names the module
    let c = run("from Sample.Nat use ℕ\n\nabbrev pub a : ℕ\na = Sample.Nat.zero\n");
    all_admitted(&c);
    // a whole path alone
    let c = run("from Sample.Nat use ℕ\n\nabbrev pub a : ℕ\na = Sample.Arith.three\n");
    all_admitted(&c);
    assert!(
        c.modules.iter().any(|m| m.name == "Sample.Arith"),
        "it is fetched"
    );
    // down from the qualifier of a plug-in's module to the module below it, with a line for that module or without
    for header in [
        "use Sample.Pair",
        "use Sample.Pair\nfrom Sample.Pair.Below use low",
    ] {
        let c = run(&format!(
            "{header}\n\nabbrev pub a : Type 1\na = Pair.Below.low\n"
        ));
        all_admitted(&c);
        assert!(
            c.modules.iter().any(|m| m.name == "Sample.Pair.Below"),
            "it is fetched"
        );
    }
    // a term that a front end hands over, whose entry imports the plug-in's module for its own ends
    use crate::session::entry::{Entry, GuestScope, ImportLine};
    super::with_large_stack(move |stack| {
        let mut resolve =
            WithPlugins::new(behind(Map::default()), toys()).expect("each root is a library");
        let lines = [ImportLine {
            module: "Sample.Arith".to_string(),
            at: Span::default(),
        }];
        let opts = CheckOptions::on(stack);
        let mut entry = Entry::open("Host", &lines, &mut resolve, opts).expect("opens");
        let src = "Sample.Arith.three";
        let mut names = crate::names::NameTable::unbranded(src);
        let mut g = entry.builder().group(&[], &[]);
        let at = Span::new(0, src.len());
        (entry.term(&mut names, &mut g, at, &GuestScope::default()))
            .expect_err("no line of the scope names the module");
    });
}

/// A term inside a use of syntax in a FILE, which the plug-in's `build` has antt read (`Scope::term`), is a part of the file's text: antt reads it with the
/// file's own scope checker. So a path in it leads into a plug-in's module as anywhere else in the file, and the loader fetches the module: the
/// reading ahead runs `build`.
#[test]
fn a_path_inside_a_use_of_syntax_is_read_as_the_text_around_it_is() {
    let c = run(
        "from Sample.Arith use syntax ⟦◌⟧\n\nabbrev pub a : Type 1\na = ⟦{Sample.Pair.Below.low}⟧\n",
    );
    all_admitted(&c);
    assert!(
        c.modules.iter().any(|m| m.name == "Sample.Pair.Below"),
        "it is fetched"
    );
    // The same use of syntax in a term that a front end hands over is read with that term's scope checker, which has only what the lines of the scope
    // name: the path is refused, though the entry imports the module for its own ends.
    use crate::session::entry::{Entry, GuestScope, ImportLine};
    super::with_large_stack(move |stack| {
        let mut resolve =
            WithPlugins::new(behind(Map::default()), toys()).expect("each root is a library");
        let line = |module: &str| ImportLine {
            module: module.to_string(),
            at: Span::default(),
        };
        let lines = [line("Sample.Arith"), line("Sample.Pair.Below")];
        let opts = CheckOptions::on(stack);
        let mut entry = Entry::open("Host", &lines, &mut resolve, opts).expect("opens");
        let scope = GuestScope {
            uses: super::leaves(&["Sample.Arith.{syntax ⟦◌⟧}"]),
            ..GuestScope::default()
        };
        // (the control: the syntax is read there)
        for (src, read) in [("⟦{Type 0}⟧", true), ("⟦{Sample.Pair.Below.low}⟧", false)] {
            let mut names = crate::names::NameTable::unbranded(src);
            let mut g = entry.builder().group(&[], &[]);
            let at = Span::new(0, src.len());
            let term = entry.term(&mut names, &mut g, at, &scope);
            assert_eq!(term.is_ok(), read, "{src}");
        }
    });
}

/// So an item of a plug-in's module that no `use` line of the file names is printed with a line that has its whole path. The whole name is read, and so is the print under that line.
#[test]
fn an_item_of_a_plugins_module_that_no_line_names_is_printed_with_its_path_and_read_back() {
    use super::supposed_lines::{glued_with_lines, lines_and_text};
    // (the goal, and whether anything was refused)
    let goal = |header: &str, ty: &str| {
        let text = format!("from Sample.Arith use three\n{header}\nabbrev pub a : {ty}\na = ?\n");
        let c = run(&text);
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        let a = c.decls.iter().find(|d| d.name == "a").expect("a");
        (a.goals.first().map(glued_with_lines), a.errors.is_empty())
    };
    let read = |text: &str| (Some(text.to_string()), true);
    const WHOLE: &str = "Path ℕ three three | from Sample.Nat use ℕ";
    for (header, printed) in [
        ("", WHOLE),
        ("from Sample.Nat use zero\n", WHOLE),
        ("use Sample.Nat\n", "Path Nat.ℕ three three"),
    ] {
        for written in ["Prim.Path _ three three", "Path Sample.Nat.ℕ three three"] {
            assert_eq!(goal(header, written), read(printed), "{header}");
        }
        let (lines, printed) = lines_and_text(printed);
        assert_eq!(goal(&(lines + header), printed), read(printed), "{header}");
    }
}

/// An item of a module BELOW one that the header brings under a qualifier is printed behind that qualifier, down the children that the plug-in gives, as for a
/// file's module. That is pasted and read back.
#[test]
fn an_item_is_printed_down_from_a_qualifier_into_a_plugins_module() {
    // (the goal, and whether anything was refused)
    let goal = |header: &str, ty: &str| {
        let c = run(&format!("{header}\nabbrev pub a : {ty}\na = ?\n"));
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        let a = c.decls.iter().find(|d| d.name == "a").expect("a");
        let goal = a.goals.first().and_then(|g| g.goal.as_ref());
        (goal.map(|shown| shown.glued.clone()), a.errors.is_empty())
    };
    let read = |text: &str| (Some(text.to_string()), true);
    for (header, printed) in [
        ("use Sample.Pair\n", "Pair.Below.low"),
        ("use Sample.Pair as Q\n", "Q.Below.low"),
    ] {
        assert_eq!(
            goal(header, "Sample.Pair.Below.low"),
            read(printed),
            "{header}"
        );
        assert_eq!(goal(header, printed), read(printed), "{header}");
    }
}

#[test]
fn two_modules_syntax_under_two_pairs() {
    let src = "\
from Sample.Nat use ℕ, ◌+◌
from Sample.Arith use syntax ⟦◌⟧
from Sample.Twice use syntax ⟦◌⟧ as ⟪◌⟫

abbrev pub a : ℕ
a = ⟦2⟧ + ⟪2⟫
";
    let c = run(src);
    all_admitted(&c);
    assert_eq!(value(&c, "a"), numeral(6));
}

/// In a file a plug-in builds its term in the scope checker's own group, whose builder counts no depth
/// ([`crate::scope::Scoper::new`]). So a term that nests very deep is not refused at the use, as
/// [`crate::session::entry::Entry::term`] refuses it. A later pass's stack probe refuses the declaration,
/// the process lives, and the file goes on.
#[test]
fn in_a_file_a_plugins_very_deep_term_is_refused_at_the_stack_limit_and_the_file_goes_on() {
    for n in [3_000_000u32, 4_000_000] {
        let src = format!(
            "from Sample.Nat use ℕ\nfrom Sample.Arith use syntax ⟦◌⟧\n\n\
             abbrev pub deep : ℕ\ndeep = ⟦{n}⟧\n\nabbrev pub after : ℕ\nafter = ⟦1⟧\n"
        );
        let c = run(&src);
        assert!(c.stopped.is_none(), "{n}: {:?}", c.stopped);
        let why = format!("{:?}", the_error(&c, "deep").kind);
        assert!(why.contains("ResourceLimit"), "{n}: {why}");
        let said = the_error(&c, "deep").message.to_string();
        assert!(
            said.contains("deep recursion") || said.contains("deep nesting"),
            "{n}: {said}"
        );
        assert_eq!(value(&c, "after"), numeral(1), "{n}");
    }
}

/// The operator `◌^⟦◌⟧`, declared and used in a file that imports `⟦◌⟧`.
#[test]
fn an_operator_that_holds_the_delimiters_still_works() {
    let src = "\
from Sample.Nat use ℕ, ◌+◌
from Sample.Arith use syntax ⟦◌⟧

infixl 20 ◌^⟦◌⟧
abbrev pub ◌^⟦◌⟧ : ℕ → ℕ → ℕ
x ^⟦ n ⟧ = x + n

abbrev pub a : ℕ
a = ⟦1⟧ ^⟦ ⟦2⟧ ⟧
";
    let c = run(src);
    all_admitted(&c);
    assert_eq!(value(&c, "a"), numeral(3));
}

/// A plug-in's own module may be a skeleton: a text of names whose terms are all built, through
/// syntax that it imports from another module of the root.
#[test]
fn a_plugins_module_may_use_the_plugins_syntax() {
    let c =
        run("from Sample.Skeleton use five\nfrom Sample.Nat use ℕ\n\nabbrev pub a : ℕ\na = five\n");
    all_admitted(&c);
    assert_eq!(value(&c, "a"), numeral(5));
}

/// A library's module imports a plug-in's module as a file does.
#[test]
fn a_librarys_module_imports_syntax() {
    let lib = "from Sample.Nat use ℕ\nfrom Sample.Arith use syntax ⟦◌⟧\n\nabbrev pub four : ℕ\nfour = ⟦2 + 2⟧\n";
    let c = run_with(
        || Toy::new(1),
        &[("Lib", lib)],
        "from Lib use four\nfrom Sample.Nat use ℕ\n\nabbrev pub a : ℕ\na = four\n",
    );
    all_admitted(&c);
    assert_eq!(value(&c, "a"), numeral(4));
}

/// A plug-in makes binders that stand for nothing written, any number at one place, in one
/// another's scope. No text names one: the `a` inside the body's antt is the file's own.
#[test]
fn binders_that_stand_for_nothing_written() {
    let src = "\
from Sample.Nat use ℕ, suc
from Sample.Arith use syntax ⟦◌⟧

abbrev pub k : ℕ → ℕ → ℕ → ℕ
k = ⟦const 2⟧

abbrev pub a : ℕ
a = k ⟦5⟧ ⟦6⟧ ⟦7⟧

abbrev pub not-captured : ℕ → ℕ → ℕ → ℕ
not-captured = ⟦const {suc a}⟧

abbrev pub b : ℕ
b = not-captured ⟦5⟧ ⟦6⟧ ⟦7⟧

abbrev pub nested : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
nested = ⟦const const 1⟧

abbrev pub holed : ℕ → ℕ → ℕ → ℕ
holed = ⟦const ?⟧
";
    let c = run(src);
    assert!(c.stopped.is_none(), "{:?}", c.stopped);
    // (the header brings `suc`, and not `zero`)
    let numeral = |n| numeral_as(n, "suc", "Sample.Nat.zero");
    assert_eq!(value(&c, "a"), numeral(2));
    assert_eq!(value(&c, "b"), numeral(3));
    let status = |name: &str| c.decls.iter().find(|d| d.name == name).unwrap().status;
    assert_eq!(status("nested"), Status::Admitted);
    // a goal shows them by their hints, told apart from the file's own `a` and `b` as any binder is
    let holed = c.decls.iter().find(|d| d.name == "holed").unwrap();
    let shown: Vec<&str> = holed.goals[0]
        .context
        .iter()
        .map(|e| e.name.as_str())
        .collect();
    assert_eq!(shown, ["a'", "b'", "c"]);
}

/// A use of imported syntax inside a nested action `(← …)` of a `do` statement, the use that the action was asked for. The bracket is read as
/// any term is, with what is in scope at its statement's start: the variable of an earlier statement reaches the antt term in its braces. A goal beside
/// it quotes the action as it is written, bracket and all, in the line of the variable that stands for what it gave. Inside the bracket's own text nothing is
/// lifted: that text is the plug-in's.
#[test]
fn a_bracket_inside_a_nested_action_is_read_as_any_term() {
    let src = "\
from Sample.Nat use ℕ, zero, suc, ◌+◌
from Sample.Arith use syntax ⟦◌⟧

abbrev ◌>>=◌ : ℕ → (ℕ → ℕ) → ℕ
◌>>=◌ m f = f m

abbrev pub lifted : ℕ
lifted = do
  a ← ⟦1⟧
  suc (← ⟦{a} + 2⟧) + (← ⟦3⟧)

abbrev pub named : ℕ
named = do
  a ← ⟦1⟧
  b ← ⟦{a} + 2⟧
  c ← ⟦3⟧
  suc b + c

abbrev pub holed : ℕ
holed = do suc (← ⟦2 + 2⟧) + ?

abbrev pub inside : ℕ
inside = do suc ⟦{(← zero)} + 1⟧
";
    let c = run(src);
    assert!(c.stopped.is_none(), "{:?}", c.stopped);
    let numeral = |n| numeral_as(n, "suc", "zero");
    assert_eq!(value(&c, "lifted"), numeral(7));
    assert_eq!(value(&c, "named"), numeral(7));
    let holed = c.decls.iter().find(|d| d.name == "holed").unwrap();
    let shown: Vec<String> = (holed.goals[0].context.iter())
        .map(crate::report::entry_text)
        .collect();
    assert_eq!(
        shown,
        [
            "x : ℕ  (not in scope: what `(← ⟦2 + 2⟧)` gave; to name it, write `x ← ⟦2 + 2⟧` as a statement before the one that holds the action (the actions to its left first), and `x` in the action's place)"
        ]
    );
    let words = the_error(&c, "inside").words().into_owned();
    assert!(
        words.contains("a nested action `(← t)` runs just before the statement"),
        "{words}"
    );
}

/// With the marker in the import line, a plug-in's module may export an ordinary operator spelled as
/// syntax is, and a file may use it beside syntax under another pair.
#[test]
fn an_ordinary_operator_spelled_like_syntax() {
    let src = "\
from Sample.Nat use ℕ
from Sample.Ordinary use ⟦◌⟧
from Sample.Arith use syntax ⟦◌⟧ as ⟪◌⟫

abbrev pub a : ℕ
a = ⟦ ⟪2⟫ ⟧
";
    let c = run(src);
    all_admitted(&c);
    assert_eq!(value(&c, "a"), numeral(3));
}

// -------------------------------------------------------------------------------- re-entrance

/// A body may hold antt again, which sees the binders around the use and the file's imports, and
/// may hold bodies again.
#[test]
fn a_body_holds_antt_that_holds_a_body() {
    let src = "\
from Sample.Nat use ℕ, suc, ◌+◌
from Sample.Arith use syntax ⟦◌⟧

abbrev pub add1 : ℕ → ℕ
add1 = λ n. ⟦1 + {n}⟧

abbrev pub deep : ℕ → ℕ
deep n = ⟦1 + {suc ⟦1 + {let m = n + n in ⟦{m} + 1⟧}⟧}⟧

abbrev pub a : ℕ
a = add1 ⟦2⟧

abbrev pub b : ℕ
b = deep ⟦1⟧

abbrev pub binds : ℕ
binds = ⟦{let k : ℕ = ⟦2⟧ in k + k}⟧
";
    let c = run(src);
    all_admitted(&c);
    // (the header brings `suc`, and not `zero`)
    let numeral = |n| numeral_as(n, "suc", "Sample.Nat.zero");
    assert_eq!(value(&c, "a"), numeral(3));
    assert_eq!(value(&c, "b"), numeral(6));
    assert_eq!(value(&c, "binds"), numeral(4));
    // (each of the 8 uses twice: the text is read with nothing elaborated, and then checked)
    assert_eq!(
        c.calls,
        (16, 3),
        "calls of `build`, and how deep in one another"
    );
}

/// An error at any depth is reported at its own place in the one text.
#[test]
fn an_error_inside_a_nest_lands_at_its_place() {
    let src = "\
from Sample.Nat use ℕ, suc
from Sample.Arith use syntax ⟦◌⟧

abbrev pub a : ℕ → ℕ
a n = ⟦1 + {suc ⟦{nope} + oops⟧}⟧

abbrev pub b : ℕ
b = ⟦{suc )}⟧

abbrev pub c : ℕ
c = ⟦{}⟧
";
    let c = run(src);
    assert!(c.stopped.is_none(), "{:?}", c.stopped);
    let e = the_error(&c, "a");
    assert_eq!(e.span.text(src), "nope");
    assert!(
        e.message.finding().contains("`nope` is not in scope"),
        "{}",
        e.message.finding()
    );
    let e = the_error(&c, "b");
    assert_eq!(
        (e.span.text(src), e.span.start as usize),
        (")", src.find(")}").unwrap())
    );
    let e = the_error(&c, "c");
    assert!(
        e.message.finding().contains("expected a term"),
        "{}",
        e.message.finding()
    );
}

/// A term inside a body is parsed from tokens of its own, which the tree numbers on from the text's
/// (`parse::parse_term`). So in the parser a token's number is not its place among the tokens in
/// hand: `Parser::pos_of` gives that, and `TokIx::ix` would point past them.
#[test]
fn the_parser_takes_no_tokens_number_for_its_place() {
    let parser = include_str!("../parse.rs");
    let slips: Vec<&str> = (parser.lines())
        .filter(|l| l.replace("self.ix()", "").contains(".ix()"))
        .collect();
    assert!(slips.is_empty(), "write `self.pos_of(t)`: {slips:#?}");
    // (each of these is refused at a token that the parser went back to)
    let header = "from Sample.Nat use ℕ\nfrom Sample.Arith use syntax ⟦◌⟧\n\nabbrev pub a : ℕ\n";
    // (with the text that the refusal starts at)
    for (body, at) in [
        ("a = ⟦{rw (p,) a}⟧\n", "(p,)"),
        ("a = ⟦{(a,)}⟧\n", "(a,)"),
        ("a = ⟦{(a}⟧\n", "}"),
        ("a = ⟦{coe a}⟧\n", "coe"),
    ] {
        let src = format!("{header}{body}");
        let c = run(&src);
        assert!(c.stopped.is_none(), "{src}: {:?}", c.stopped);
        let e = the_error(&c, "a");
        // (the braces of the body)
        let braces = |c| header.len() + body.find(c).unwrap();
        let inside = braces('{')..=braces('}');
        assert!(inside.contains(&(e.span.start as usize)), "{src}: {e:?}");
        assert!(src[e.span.start as usize..].starts_with(at), "{src}: {e:?}");
        assert!(!e.message.finding().contains("end of file"), "{src}: {e:?}");
    }
}

/// Two syntax exports in one file, each nested in the other. The body of `⌜◌⌝` is antt, and the
/// brackets in it are bound there.
#[test]
fn two_pairs_nest_in_each_other_both_ways() {
    let src = "\
from Sample.Nat use ℕ, suc, ◌+◌
from Sample.Arith use syntax ⟦◌⟧, syntax ⌜◌⌝

abbrev pub a : ℕ
a = ⌜ suc ⟦1 + 1⟧ + ⟦2⟧ ⌝

abbrev pub b : ℕ
b = ⟦1 + ⌜ suc ⟦1⟧ ⌝⟧

abbrev pub c : ℕ
c = ⌜ ⟦1 + ⌜ suc ⟦1⟧ ⌝⟧ + ⌜⟦1⟧⌝ ⌝
";
    let c = run(src);
    all_admitted(&c);
    // (the header brings `suc`, and not `zero`)
    let numeral = |n| numeral_as(n, "suc", "Sample.Nat.zero");
    assert_eq!(value(&c, "a"), numeral(5));
    assert_eq!(value(&c, "b"), numeral(3));
    assert_eq!(value(&c, "c"), numeral(4));
}

/// Each body's end is found by its own pair alone. So of two pairs that cross, the outer one closes
/// where ITS closer stands, and the inner opener is then left open in what is read as the body.
#[test]
fn two_pairs_that_cross() {
    let src = "\
from Sample.Nat use ℕ
from Sample.Arith use syntax ⟦◌⟧, syntax ⌜◌⌝

abbrev pub a : ℕ
a = ⌜ ⟦ ⌝ ⟧
";
    assert_eq!(body_end("⌜ ⟦ ⌝ ⟧", "⌜".len(), "⌜", "⌝"), Some("⌜ ⟦ ".len()));
    let c = run(src);
    let e = the_error(&c, "a");
    assert_eq!(e.span.start as usize, src.find("⟦ ⌝").unwrap());
    assert!(
        e.message
            .finding()
            .starts_with("this `⟦` is not closed by a `⟧`"),
        "{}",
        e.message.finding()
    );
}

// ----------------------------------------------------------------------------- antt as the guest

/// Another front end's text, with antt terms in braces. The front end finds each term's end by the
/// one rule, has antt read the term into its own group, and binds what the brackets became.
#[test]
fn antt_reads_a_term_of_another_front_ends_text() {
    use crate::build::Lhs;
    use crate::names::NameTable;
    use crate::session::entry::{Entry, GuestScope, GuestUse, ImportLine};
    let src = "fn pre(len, src) : { ℕ → ℕ → ℕ } requires { ⟦len⟧ + suc ⟦src⟧ + k }\n\
               fn use : { Id ℕ (pre ⟦1⟧ ⟦2⟧) ⟦1 + 3 + 1⟧ } proof { refl }\n\
               fn bad : { ℕ } is { suc nope }\n";
    let statuses = antt_terms::with_large_stack(move |stack| {
        let toy = Arc::new(Toy::new(1));
        let plugins = Plugins::new(vec![Arc::clone(&toy) as Arc<dyn Plugin>]).expect("one toy");
        let mut resolve =
            WithPlugins::new(behind(Map::default()), plugins).expect("each root is a library");
        let line = |module: &str| ImportLine {
            module: module.to_string(),
            at: Span::default(),
        };
        let opts = CheckOptions::on(stack);
        let lines = [line("Sample.Nat"), line("Sample.Arith")];
        let mut entry = Entry::open("Host", &lines, &mut resolve, opts).expect("opens");
        let mut names = NameTable::unbranded(src);
        let mut builder = entry.builder();
        let mut scope = GuestScope {
            uses: super::leaves(&["Sample.Nat.{ℕ, suc, ◌+◌}", "Sample.Arith.{syntax ⟦◌⟧}"]),
            ..GuestScope::default()
        };
        // the k-th `{ … }` after `from`, by the rule that both sides share
        let braces = |from: usize, k: usize| {
            let mut at = from;
            let mut found = Span::default();
            for _ in 0..=k {
                let open = at + src[at..].find('{').expect("a brace") + 1;
                let close = body_end(src, open, "{", "}").expect("closed");
                (found, at) = (Span::new(open, close), close + 1);
            }
            found
        };
        let place = |what: &str| {
            let at = src.find(what).expect("in the text");
            Span::new(at, at + what.len())
        };

        // ---- `pre`: the clause's brackets are hoisted, and the front end binds them
        let mut g = builder.group(&[], &[]);
        let ty = entry
            .term(&mut names, &mut g, braces(0, 0), &scope)
            .expect("the type");
        // (a variable that the front end binds around the clause, lent under a spelling)
        let k = Var::named(&mut names, &nm("pre"), place("pre")).expect("a name");
        scope.locals = vec![(nm("k"), k)];
        toy.hoisting.set(true);
        let clause = braces(0, 1);
        let body = entry
            .term(&mut names, &mut g, clause, &scope)
            .expect("the clause");
        toy.hoisting.set(false);
        let hoisted = g.hoisted();
        scope.locals.clear();
        assert_eq!(
            hoisted.iter().map(|(_, b)| b.text(src)).collect::<Vec<_>>(),
            ["len", "src"]
        );
        // `let k = 1 in λ ⟦ ⟦. body`, each binder made AFTER its uses
        let binds = hoisted.iter().map(|(x, _)| LamBind::Name(*x)).collect();
        let lam = g.lam(binds, body, clause);
        let parts = Let {
            pat: LetBind::Name(k),
            ty: Some(
                entry
                    .term(&mut names, &mut g, place("ℕ"), &scope)
                    .expect("ℕ"),
            ),
            value: entry
                .term(&mut names, &mut g, place("⟦1⟧"), &scope)
                .expect("⟦1⟧"),
            body: lam,
        };
        let whole = g.let_(parts, clause);
        g.clause(Lhs::Alias, whole, Vec::new(), clause);
        let name = names.name(&nm("pre"), place("pre")).expect("a name");
        let out = entry.submit(&names, &g.function(name, ty).expect("closes"));
        assert!(out.refused.is_none(), "{:?}", out.refused);
        let mut statuses = vec![(out.reports[0].name.clone(), out.reports[0].status)];
        scope.globals.push(crate::scope::Import {
            own: Default::default(),
            passes: Default::default(),
            spelling: "pre".into(),
            global: out.minted[0].1,
            fixity: None,
            public: true,
            unfold: true,
        });

        // ---- `use`: nothing hoisted; it names what the earlier group declared
        let from = src.find("fn use").expect("the second line");
        let mut g = builder.group(&[], &[]);
        let ty = entry
            .term(&mut names, &mut g, braces(from, 0), &scope)
            .expect("the type");
        let body = entry
            .term(&mut names, &mut g, braces(from, 1), &scope)
            .expect("refl");
        g.clause(Lhs::Alias, body, Vec::new(), braces(from, 1));
        let name = names.name(&nm("use"), place("use")).expect("a name");
        let out = entry.submit(&names, &g.function(name, ty).expect("closes"));
        assert!(out.refused.is_none(), "{:?}", out.refused);
        assert!(
            out.reports[0].errors.is_empty(),
            "{:?}",
            out.reports[0].errors
        );
        statuses.push((out.reports[0].name.clone(), out.reports[0].status));

        // ---- an error lands at its place in the front end's text
        let from = src.find("fn bad").expect("the third line");
        let mut g = builder.group(&[], &[]);
        let e = entry
            .term(&mut names, &mut g, braces(from, 1), &scope)
            .expect_err("nope");
        assert_eq!(e.at.text(src), "nope");
        assert!(
            e.message.to_string().contains("`nope` is not in scope"),
            "{}",
            e.message
        );
        // and a leaf that is refused at the place that the front end gave for it
        scope.uses.push(GuestUse {
            places: vec![place("bad"); 3],
            ..super::leaves(&["Sample.Nat.{nothing}"]).remove(0)
        });
        let e = entry
            .term(&mut names, &mut g, braces(from, 0), &scope)
            .expect_err("nothing");
        assert_eq!(
            (e.at.text(src), e.message.to_string().as_str()),
            (
                "bad",
                "module `Sample.Nat` has no `nothing` that can be named from here"
            )
        );
        statuses
    });
    assert_eq!(
        statuses,
        [
            ("pre".to_string(), Status::Admitted),
            ("use".to_string(), Status::Admitted)
        ]
    );
}

/// A front end over `src` with the toy registered and the toy's modules imported.
struct Host<'s> {
    toy: Arc<Toy>,
    entry: crate::session::entry::Entry<'static>,
    names: crate::names::NameTable<'s, 'static>,
    builder: crate::build::Builder<'static>,
}

fn as_a_host<T: Send + 'static>(
    src: &'static str,
    f: impl FnOnce(&mut Host<'static>) -> T + Send + 'static,
) -> T {
    as_a_host_over(&[], src, f)
}

/// [`as_a_host`], whose entry also imports the hand-written modules `written`, each a name and a text.
fn as_a_host_over<T: Send + 'static>(
    written: &'static [(&'static str, &'static str)],
    src: &'static str,
    f: impl FnOnce(&mut Host<'static>) -> T + Send + 'static,
) -> T {
    use crate::session::entry::{Entry, ImportLine};
    antt_terms::with_large_stack(move |stack| {
        let toy = Arc::new(Toy::new(1));
        let plugins = Plugins::new(vec![Arc::clone(&toy) as Arc<dyn Plugin>]).expect("one toy");
        let texts = (written.iter().map(|(n, t)| (n.to_string(), t.to_string()))).collect();
        let mut resolve = WithPlugins::new(behind(texts), plugins).expect("each root is a library");
        let lines: Vec<ImportLine> = (["Sample.Nat", "Sample.Arith", "Sample.Twice"].into_iter())
            .chain(written.iter().map(|(name, _)| *name))
            .map(|module| ImportLine {
                module: module.to_string(),
                at: Span::default(),
            })
            .collect();
        let opts = CheckOptions::on(stack);
        let entry = Entry::open("Host", &lines, &mut resolve, opts).expect("opens");
        let builder = entry.builder();
        f(&mut Host {
            toy,
            entry,
            names: crate::names::NameTable::unbranded(src),
            builder,
        })
    })
}

/// The leaves of the `use` tree `tree`, with every word of them placed at `at`.
fn leaves_at(tree: &str, at: Span) -> Vec<crate::session::entry::GuestUse> {
    let placed = |leaf: crate::session::entry::GuestUse| crate::session::entry::GuestUse {
        places: vec![at; leaf.path.len() + 1],
        rename_at: Some(at),
        ..leaf
    };
    super::leaves(&[tree]).into_iter().map(placed).collect()
}

fn place(src: &str, what: &str) -> Span {
    let at = src.find(what).expect("in the text");
    Span::new(at, at + what.len())
}

/// Leaves given as data are read as written ones are: one export that two leaves bring is one
/// import.
#[test]
fn two_leaves_of_one_name_are_one_import() {
    let src = "{ ℕ → ℕ }";
    let lines =
        "from Sample.Nat use ℕ, suc\nfrom Sample.Nat use ℕ\n\nabbrev pub x : Type 0\nx = ℕ → ℕ\n";
    all_admitted(&run(lines));
    as_a_host(src, move |h| {
        let scope = crate::session::entry::GuestScope {
            uses: super::leaves(&["Sample.Nat.{ℕ, suc}", "Sample.Nat.{ℕ}"]),
            ..Default::default()
        };
        let mut g = h.builder.group(&[], &[]);
        let read = (h.entry).term(&mut h.names, &mut g, place(src, "ℕ → ℕ"), &scope);
        assert!(read.is_ok(), "{:?}", read.err().map(|e| e.message));
    });
}

/// What is refused of a word of a leaf is reported where the host's text writes the word, as it is in a file, if the leaf says where ([`crate::plugin::use_tree_at`] does). Of a
/// leaf that has no places, all is reported at the term.
#[test]
fn a_word_of_a_leaf_is_refused_where_it_stands() {
    let src = "use Sample.Nat.{ℕ, nope}; use Sample.Gone; use Sample.Arith as A; use Sample.Nat as A; { ℕ }";
    for (trees, word, said) in [
        (
            vec!["Sample.Nat.{ℕ, nope}"],
            "nope",
            "has no `nope` that can be named from here",
        ),
        (
            vec!["Sample.Gone"],
            "Sample.Gone",
            "no module that this path begins with is at hand for the term",
        ),
        (
            vec!["Sample.Arith as A", "Sample.Nat as A"],
            "A; {",
            "`A` already names module `Sample.Arith` here",
        ),
    ] {
        let term = place(src, "ℕ }").start as usize;
        let term = Span::new(term, term + "ℕ".len());
        for placed in [true, false] {
            let trees = trees.clone();
            let r = as_a_host(src, move |h| {
                let stack = antt_terms::StackBudget::UNLIMITED;
                let read = |tree: &&str| crate::plugin::use_tree_at(src, place(src, tree), stack);
                let uses = match placed {
                    true => (trees.iter().flat_map(|tree| read(tree).expect("reads"))).collect(),
                    false => super::leaves(&trees),
                };
                let scope = crate::session::entry::GuestScope {
                    uses,
                    ..Default::default()
                };
                let mut g = h.builder.group(&[], &[]);
                (h.entry)
                    .term(&mut h.names, &mut g, term, &scope)
                    .expect_err("refused")
            });
            assert!(
                r.message.to_string().contains(said),
                "{word}: {}",
                r.message
            );
            let at = match placed {
                // (the word alone, found by what follows it where it stands twice)
                true => {
                    let found = place(src, word).start as usize;
                    Span::new(found, found + word.trim_end_matches("; {").len())
                }
                false => term,
            };
            assert_eq!(r.at, at, "{word}, placed: {placed}");
        }
    }
}

/// An escape in a `use` tree counts in a host's text as it does in a file. A rename that is written escaped is not held to the rule for operator names, and the same rename
/// written bare is.
#[test]
fn an_escape_in_a_hosts_use_tree_counts_as_in_a_file() {
    all_admitted(&run(
        "from Sample.Nat use ℕ as a__b\n\nabbrev pub x : Type 0\nx = a__b\n",
    ));
    let src = "use «Sample».Nat.{ℕ as a__b}; use Sample.Nat.{ℕ as a◌◌b}; { a__b }";
    let stack = antt_terms::StackBudget::UNLIMITED;
    let read = |tree: &str| crate::plugin::use_tree_at(src, place(src, tree), stack);
    // (the bare rename is refused as the tree is read: it is bound here, and no file binds such a word)
    let refused = read("Sample.Nat.{ℕ as a◌◌b}").expect_err("refused");
    let refused = refused.message.to_string();
    assert!(
        refused.contains("`a◌◌b` is no operator's name"),
        "{refused}"
    );
    let uses = read("«Sample».Nat.{ℕ as a__b}").expect("reads");
    let read = as_a_host(src, move |h| {
        let scope = crate::session::entry::GuestScope {
            uses,
            ..Default::default()
        };
        let mut g = h.builder.group(&[], &[]);
        let term = place(src, "a__b }").start as usize;
        let term = Span::new(term, term + "a__b".len());
        (h.entry)
            .term(&mut h.names, &mut g, term, &scope)
            .map(|_| ())
    });
    assert!(read.is_ok(), "{:?}", read.err().map(|e| e.message));
}

/// A guest's term is laid out by itself (spec §2.2 (5f)): a `do` block in it opens at its first
/// statement's column, in the middle of a line of the host's text, and what is refused in the block
/// is refused at its statement.
#[test]
fn a_guests_term_may_hold_a_do_block() {
    let src = "ensures { do a ← suc\n             b ← suc\n             suc }\nrequires { do suc }";
    as_a_host(src, move |h| {
        let scope = crate::session::entry::GuestScope {
            uses: super::leaves(&["Sample.Nat.{ℕ, suc}"]),
            ..Default::default()
        };
        let mut g = h.builder.group(&[], &[]);
        let read = (h.entry).term(&mut h.names, &mut g, place(src, "do suc"), &scope);
        assert!(read.is_ok(), "{:?}", read.err().map(|e| e.message));
        let block = Span::new(src.find("do a").unwrap(), src.find(" }\nrequires").unwrap());
        let refused = (h.entry)
            .term(&mut h.names, &mut g, block, &scope)
            .expect_err("the scope lends no `◌>>=◌`");
        assert!(
            refused
                .message
                .to_string()
                .contains("no `◌>>=◌` is in scope where this block stands"),
            "{}",
            refused.message
        );
        assert_eq!(refused.at, place(src, "a ← suc"));
    });
}

/// …and on one line (spec §2.2 (6)): no bracket of the host's is seen around the term, so each `;` stands
/// between two statements, also after a use of imported syntax.
#[test]
fn a_guests_do_block_may_stand_on_one_line() {
    let src = "requires { λ ◌>>=◌ ◌>>◌ k. do v ← ⟦1⟧ ; suc v ; k λ r. do w ← ⟦2⟧ ; suc w }\nensures { do a ← ⟦1⟧ ; suc suc ; suc }";
    as_a_host(src, move |h| {
        let scope = crate::session::entry::GuestScope {
            uses: super::leaves(&["Sample.Nat.{ℕ, suc}", "Sample.Arith.{syntax ⟦◌⟧}"]),
            ..Default::default()
        };
        let mut g = h.builder.group(&[], &[]);
        let term = Span::new(
            src.find("λ ◌>>=◌").unwrap(),
            src.find(" }\nensures").unwrap(),
        );
        let read = (h.entry).term(&mut h.names, &mut g, term, &scope);
        assert!(read.is_ok(), "{:?}", read.err().map(|e| e.message));
        // what is refused in a statement is refused at that statement, the `;` left out
        let block = Span::new(src.find("do a").unwrap(), src.len() - 2);
        let refused = (h.entry)
            .term(&mut h.names, &mut g, block, &scope)
            .expect_err("the scope lends neither name");
        assert_eq!(refused.at, place(src, "a ← ⟦1⟧"), "{}", refused.message);
    });
}

/// `Bracket::file` is the module that the entry is in, not the one that it was opened with.
#[test]
fn a_guests_bracket_is_told_the_module_in_force() {
    let src = "{ ⟦1⟧ }";
    let files = as_a_host(src, move |h| {
        let scope = crate::session::entry::GuestScope {
            uses: super::leaves(&["Sample.Arith.{syntax ⟦◌⟧}"]),
            ..Default::default()
        };
        for next in [None, Some("Host.Second"), Some("Third")] {
            if let Some(next) = next {
                h.entry.next_module(next).expect("a new module");
            }
            let mut g = h.builder.group(&[], &[]);
            let read = (h.entry).term(&mut h.names, &mut g, place(src, "⟦1⟧"), &scope);
            assert!(read.is_ok());
        }
        h.toy.files.take()
    });
    let files: Vec<Option<&str>> = files.iter().map(|f| f.as_deref()).collect();
    assert_eq!(files, [Some("Host"), Some("Host.Second"), Some("Third")]);
}

/// So is a bracket in the text of a module that its plug-in has and does not build, which the resolver behind the plug-in gave.
#[test]
fn a_bracket_in_a_text_that_the_resolver_gave_is_told_its_module() {
    let files = super::with_large_stack(move |stack| {
        let toy = Arc::new(Toy::new(1));
        let plugins = Plugins::new(vec![Arc::clone(&toy) as Arc<dyn Plugin>]).expect("one toy");
        let mut resolve =
            WithPlugins::new(behind(Map::default()), plugins).expect("each root is a library");
        let roots = ["Sample.Skeleton".to_string()];
        let c = check_modules(&roots, &mut resolve, CheckOptions::on(stack)).expect("it opens");
        assert!(c.accepted());
        assert_eq!(
            super::computes_to(&c, "Sample.Skeleton", "five").ok(),
            Some(numeral(5))
        );
        toy.files.take()
    });
    // (`build` may be called any number of times for one use)
    let told = |file: &Option<String>| file.as_deref() == Some("Sample.Skeleton");
    assert!(!files.is_empty() && files.iter().all(told), "{files:?}");
}

/// Two leaves that bring one opener are refused when they are data as when they are written,
/// by each of the three doors that take them.
#[test]
fn two_leaves_with_one_opener_are_refused() {
    let src = "import here { ⟦1⟧ }";
    let scope = || {
        let first = super::leaves(&["Sample.Arith.{syntax ⟦◌⟧}"]);
        let second = leaves_at("Sample.Twice.{syntax ⟦◌⟧}", place(src, "here"));
        crate::session::entry::GuestScope {
            uses: [first, second].concat(),
            ..Default::default()
        }
    };
    let at = place(src, "⟦1⟧");
    #[track_caller]
    fn refused(src: &str, door: &str, r: Refusal) {
        assert_eq!(r.at.text(src), "here", "{door}: {}", r.message);
        assert!(
            r.message
                .to_string()
                .contains("`⟦` already opens the syntax")
                && r.message
                    .to_string()
                    .contains("import this one under another pair of delimiters"),
            "{door}: {}",
            r.message
        );
    }
    let r = crate::plugin::uses_in_term(src, at, &scope().syntax()).expect_err("twice");
    refused(src, "uses_in_term", r);
    let unlimited = antt_terms::StackBudget::UNLIMITED;
    let place = Place {
        column: 0,
        indent: 0,
    };
    let r = crate::fmt::format_term(src, at, &scope().syntax(), &toys(), place, unlimited)
        .expect_err("twice");
    refused(src, "format_term", r);
    let r = as_a_host(src, move |h| {
        let mut g = h.builder.group(&[], &[]);
        let r = h.entry.term(&mut h.names, &mut g, at, &scope());
        (r.expect_err("twice"), h.toy.calls.get().0)
    });
    assert_eq!(r.1, 0, "nothing is built");
    refused(src, "Entry::term", r.0);
}

/// A name that stands in no text spells what its maker gave it, whoever asks and whatever antt adds
/// to the table afterward; and a name that antt read with an escape spells what the escape encloses.
#[test]
fn a_tables_names_spell_what_they_name() {
    let src = "{ λ «in». «in» }";
    as_a_host(src, move |h| {
        let given = (h.names)
            .given(&nm("made_up"), "the host", place(src, "λ"))
            .expect("a name");
        assert_eq!(h.names.text(given), "made_up");
        let mut g = h.builder.group(&[], &[]);
        let before = h.names.toks().tokens().end();
        let at = place(src, "λ «in». «in»");
        let read = (h.entry).term(&mut h.names, &mut g, at, &Default::default());
        assert!(read.is_ok());
        let spelled: Vec<String> = (before..h.names.toks().tokens().end())
            .map(|t| h.names.of_token(crate::token::TokIx(t)))
            .map(|n| h.names.text(n).to_string())
            .collect();
        assert!(spelled.contains(&"in".to_string()), "{spelled:?}");
        assert!(!spelled.contains(&"«in»".to_string()), "{spelled:?}");
        assert_eq!(h.names.text(given), "made_up");
    });
}

/// A misuse of the builder that the host made before it called antt stays the host's: no plug-in is
/// blamed for it, and the group's closer still refuses the group.
#[test]
fn a_hosts_own_misuse_stays_on_its_group() {
    let src = "fn f { ⟦1⟧ }";
    as_a_host(src, move |h| {
        let scope = crate::session::entry::GuestScope {
            uses: super::leaves(&["Sample.Arith.{syntax ⟦◌⟧}"]),
            ..Default::default()
        };
        let mut g = h.builder.group(&[], &[]);
        let ty = g.constructor_ref(Vec::new(), place(src, "fn"));
        let body = h
            .entry
            .term(&mut h.names, &mut g, place(src, "⟦1⟧"), &scope);
        if let Err(r) = &body {
            assert!(!r.message.to_string().contains("plug-in"), "{}", r.message);
        }
        if let Ok(body) = body {
            g.clause(
                crate::build::Lhs::Alias,
                body,
                Vec::new(),
                place(src, "⟦1⟧"),
            );
        }
        let name = h.names.name(&nm("f"), Span::new(3, 4)).expect("a name");
        assert!(
            g.function(name, ty).is_err(),
            "the closer refuses the group"
        );
    });
    // a plug-in's own misuse in a host's group is still the plug-in's, and the group can be gone on with
    let src = "fn f { ⟦alien⟧ } { ⟦1⟧ } { ℕ }";
    as_a_host(src, move |h| {
        let scope = crate::session::entry::GuestScope {
            uses: super::leaves(&["Sample.Arith.{syntax ⟦◌⟧}", "Sample.Nat.{ℕ}"]),
            ..Default::default()
        };
        let mut g = h.builder.group(&[], &[]);
        let r = (h.entry)
            .term(&mut h.names, &mut g, place(src, "⟦alien⟧"), &scope)
            .expect_err("a misuse");
        assert!(r.message.to_string().ends_with(BLAME), "{}", r.message);
        let mut read = |what| {
            (h.entry)
                .term(&mut h.names, &mut g, place(src, what), &scope)
                .expect("reads")
        };
        let (ty, body) = (read("ℕ"), read("⟦1⟧"));
        g.clause(
            crate::build::Lhs::Alias,
            body,
            Vec::new(),
            place(src, "⟦1⟧"),
        );
        let name = h.names.name(&nm("f"), Span::new(3, 4)).expect("a name");
        let out = h
            .entry
            .submit(&h.names, &g.function(name, ty).expect("closes"));
        assert_eq!(out.reports[0].status, Status::Admitted, "{:?}", out.reports);
    });
}

/// antt takes a plug-in's misuse off a host's group, and the host goes on with the group. So what the
/// plug-in's call was refused for must not have stayed there. The toy adds the clause `= go` to the host's
/// group, with a `where`-function `go` of another entry. That entry imports the same modules as the host's
/// and mints the same names in the same order, so every id and name in the function is one of the host's
/// too. The host then closes the group without a clause of its own.
#[test]
fn what_a_plugins_clause_is_refused_for_does_not_stay_in_the_hosts_group() {
    use crate::build::{Lhs, MisuseKind, WhereFunction};
    use crate::names::NameRef;
    const SRC: &str = "f go { ⟦helped⟧ } { ⟦panics⟧ }";
    fn scope() -> crate::session::entry::GuestScope<'static> {
        crate::session::entry::GuestScope {
            uses: super::leaves(&["Sample.Arith.{syntax ⟦◌⟧}"]),
            ..Default::default()
        }
    }
    /// `Sample.Nat`'s export `name`.
    fn nat(h: &Host<'_>, name: &str) -> crate::ast::GlobalId {
        let exports = h.entry.imports()[0].1.as_ref().expect("Sample.Nat");
        exports.named(name)[0].global
    }
    /// The names `f` and `go`, the first that the host mints, and `go : ℕ ; go = zero` by its builder.
    fn helper(h: &mut Host<'_>) -> (NameRef<'static>, NameRef<'static>, WhereFunction<'static>) {
        let [f, go] =
            ["f", "go"].map(|word| h.names.name(&nm(word), place(SRC, word)).expect("a name"));
        let at = place(SRC, "go");
        let mut g = h.builder.group(&[], &[]);
        let body = g.constructor_ref(vec![nat(h, "zero")], at);
        g.clause(Lhs::Alias, body, Vec::new(), at);
        let ty = g.global(nat(h, "ℕ"), at);
        (f, go, g.where_function(go, ty).expect("closes"))
    }
    let of_another_entry = || as_a_host(SRC, |h| helper(h).2);
    // the control: the host itself gives it to a clause
    let theirs = of_another_entry();
    as_a_host(SRC, move |h| {
        let (f, go, _own) = helper(h);
        let at = place(SRC, "f");
        let mut g = h.builder.group(&[], &[]);
        let body = g.where_ref(go, at);
        g.clause(Lhs::Alias, body, vec![theirs], at);
        let ty = g.global(nat(h, "ℕ"), at);
        let m = g.function(f, ty).expect_err("refused");
        assert_eq!(m.kind, MisuseKind::OtherEntry, "{m}");
    });
    // What `term` answers when the toy gives the function to its clause, whether the host's group then
    // holds a misuse, and what comes of closing the group and submitting it.
    let through_the_toy = |theirs: Option<WhereFunction<'static>>| {
        as_a_host(SRC, move |h| {
            let (f, go, own) = helper(h);
            HELPER.with(|k| k.replace(Some((theirs.unwrap_or(own), go))));
            let mut g = h.builder.group(&[], &[]);
            let read = (h.entry).term(&mut h.names, &mut g, place(SRC, "⟦helped⟧"), &scope());
            let misused = g.misuse().is_some();
            let ty = g.global(nat(h, "ℕ"), place(SRC, "f"));
            let came = match g.function(f, ty) {
                Err(m) => m.to_string(),
                Ok(built) => format!("{:?}", h.entry.submit(&h.names, &built).reports[0].status),
            };
            let read = read.map(|_| ()).map_err(|r| r.message.to_string());
            (read, misused, came)
        })
    };
    let (read, misused, came) = through_the_toy(Some(of_another_entry()));
    let read = read.expect_err("a misuse");
    assert!(read.contains("a builder of another entry"), "{read}");
    assert!(read.ends_with(BLAME), "{read}");
    assert!(!misused);
    assert!(came.contains("a function with no clause"), "{came}");
    // the control: the host's own `where`-function
    assert_eq!(
        through_the_toy(None),
        (Ok(()), false, format!("{:?}", Status::Admitted))
    );
    // A panic that leaves `term` leaves another group in the host's hands than the one that it lent:
    // what the host made in that one is not placed there.
    as_a_host(SRC, |h| {
        let at = place(SRC, "f");
        let mut g = h.builder.group(&[], &[]);
        let before = g.placeholder(at);
        let unwound = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            (h.entry)
                .term(&mut h.names, &mut g, place(SRC, "⟦panics⟧"), &scope())
                .is_ok()
        }));
        assert!(unwound.is_err());
        g.clause(Lhs::Alias, before, Vec::new(), at);
        let kind = g.misuse().map(|m| m.kind.clone());
        assert_eq!(kind, Some(MisuseKind::OtherGroup));
    });
}

/// The cap on `where` blocks nested in one another holds in a host's group while antt reads a term into
/// it. The host lays a nest ready. The toy takes the group that it is lent out of its place and closes it
/// itself, as a `where`-function over that nest. At the next use it gives that function to a clause of
/// the host's next group, which the host closes. With a nest one level short of the cap laid ready, all of
/// that goes through, but for the blame for the swap. With a nest at the cap laid ready, the toy's function
/// would be one level past it, and the toy gets none.
#[test]
fn the_cap_on_where_blocks_holds_in_a_group_that_is_lent() {
    use crate::build::{Lhs, WHERE_DEPTH_LIMIT};
    const SRC: &str = "f go { ⟦takes⟧ } { ⟦helped⟧ }";
    // Whether the toy gets a function over a nest of so many levels, and whether the host's next group,
    // with that function in a clause, closes.
    let over_a_nest_of = |levels: u32| {
        as_a_host(SRC, move |h| {
            let scope = crate::session::entry::GuestScope {
                uses: super::leaves(&["Sample.Arith.{syntax ⟦◌⟧}"]),
                ..Default::default()
            };
            let [f, go] =
                ["f", "go"].map(|word| h.names.name(&nm(word), place(SRC, word)).expect("a name"));
            let at = place(SRC, "go");
            let mut nest = Vec::new();
            for _ in 0..levels {
                let mut g = h.builder.group(&[], &[]);
                let body = g.placeholder(at);
                g.clause(Lhs::Alias, body, nest, at);
                let ty = g.placeholder(at);
                nest = vec![g.where_function(go, ty).expect("within the cap")];
            }
            HELPER.with(|k| k.replace(Some((nest.pop().expect("a level"), go))));
            SPARE.with(|k| k.replace(vec![h.builder.group(&[], &[])]));
            let mut g = h.builder.group(&[], &[]);
            let r = (h.entry)
                .term(&mut h.names, &mut g, place(SRC, "⟦takes⟧"), &scope)
                .expect_err("the swap");
            assert!(r.message.to_string().ends_with(BLAME), "{}", r.message);
            if HELPER.with(|k| k.borrow().is_none()) {
                return (false, false);
            }
            let mut g = h.builder.group(&[], &[]);
            let read = (h.entry).term(&mut h.names, &mut g, place(SRC, "⟦helped⟧"), &scope);
            let ty = g.placeholder(at);
            (true, read.is_ok() && g.function(f, ty).is_ok())
        })
    };
    assert_eq!(over_a_nest_of(WHERE_DEPTH_LIMIT - 1), (true, true));
    assert_eq!(over_a_nest_of(WHERE_DEPTH_LIMIT), (false, false));
}

/// In a host's group too a plug-in's malformed node is the plug-in's fault, but for a variable that
/// nothing binds: the host binds what a plug-in leaves to it, so that is taken for the host's.
#[test]
fn a_malformed_node_in_a_hosts_group() {
    for (word, plugins) in [
        ("nowhere", true),
        ("beyond", true),
        ("notcon", true),
        ("unbound", false),
    ] {
        let src: &'static str = format!("fn f {{ ⟦1 + {word}⟧ }} {{ ℕ }}").leak();
        let refused = as_a_host(src, move |h| {
            let scope = crate::session::entry::GuestScope {
                uses: super::leaves(&["Sample.Arith.{syntax ⟦◌⟧}", "Sample.Nat.{ℕ}"]),
                ..Default::default()
            };
            let mut g = h.builder.group(&[], &[]);
            let mut read = |what| {
                (h.entry)
                    .term(&mut h.names, &mut g, place(src, what), &scope)
                    .expect("reads")
            };
            let (ty, body) = (read("ℕ"), read(&format!("⟦1 + {word}⟧")));
            g.clause(crate::build::Lhs::Alias, body, Vec::new(), place(src, "ℕ"));
            let name = h.names.name(&nm("f"), Span::new(3, 4)).expect("a name");
            let out = (h.entry).submit(&h.names, &g.function(name, ty).expect("closes"));
            assert_eq!(out.reports[0].status, Status::Rejected);
            out.refused.expect("refused")
        });
        match plugins {
            true => {
                assert_eq!(refused.span.text(src), format!("⟦1 + {word}⟧"));
                assert!(
                    refused.message.finding().ends_with(BLAME),
                    "{}",
                    refused.message.finding()
                );
            }
            false => assert!(
                refused
                    .message
                    .finding()
                    .contains("a bug in that front end"),
                "{}",
                refused.message.finding()
            ),
        }
    }
}

// ------------------------------------------------------------------------------ the three rules

/// Rule (a): a syntax import stands in the header. That is every `use` line's rule.
#[test]
fn a_syntax_import_after_a_declaration_is_refused() {
    let src = "\
from Sample.Nat use ℕ, zero

abbrev pub a : ℕ
a = zero

from Sample.Arith use syntax ⟦◌⟧
";
    let c = run(src);
    let e = c.stopped.as_ref().expect("stopped");
    assert_eq!(e.span.start as usize, src.rfind("from").unwrap());
    assert!(
        (e.message.finding()).starts_with("a `from` line stands at the top of its file"),
        "{}",
        e.message.finding()
    );
}

/// Rule (b): a syntax export is no term.
#[test]
fn a_syntax_export_is_not_first_class() {
    let src = "\
from Sample.Nat use ℕ
use Sample.Arith
from Sample.Arith use syntax ⟦◌⟧

abbrev pub app : (ℕ → ℕ) → ℕ → ℕ
app f x = f x

abbrev pub a : ℕ
a = app ⟦◌⟧ ⟦1⟧

abbrev pub b : ℕ
b = app Arith.⟦◌⟧ ⟦1⟧

abbrev pub f : ℕ → ℕ
f ⟦1⟧ = ⟦1⟧
";
    let c = run(src);
    assert!(c.stopped.is_none(), "{:?}", c.stopped);
    for (decl, at) in [("a", "⟦◌⟧"), ("b", "Arith.⟦◌⟧")] {
        let e = the_error(&c, decl);
        assert_eq!(e.span.text(src), at);
        assert!(
            e.message.finding().starts_with("`⟦◌⟧` is syntax that module `Sample.Arith` exports, not a term: it cannot be named by itself, passed or applied in part"),
            "{}",
            e.message.finding()
        );
    }
    let e = the_error(&c, "f");
    assert!(
        e.message.finding().contains("it cannot stand in a pattern"),
        "{}",
        e.message.finding()
    );
    assert_eq!(
        super::matter_term::short(e, src),
        serde_json::json!({"code": "syntax-in-a-pattern", "syntax": "⟦◌⟧"})
    );
}

/// A name that begins syntax which a `use` line brought cannot be declared. (Bare it is refused as it is read: so it is escaped here.)
#[test]
fn a_name_that_begins_syntax_is_not_declared() {
    let src = "from Sample.Nat use ℕ, zero\nfrom Sample.Arith use syntax calc {◌}\n\n«calc» : ℕ\n«calc» = zero\n";
    let c = run(src);
    let e = (c.stopped.as_ref())
        .or_else(|| c.decls.iter().find_map(|d| d.errors.first()))
        .expect("refused");
    assert_eq!(
        e.message.finding(),
        "`calc` begins syntax that is brought in here, so nothing else is called so here, escaped or not; rename it"
    );
    assert_eq!(
        super::matter_term::short(e, src),
        serde_json::json!({"code": "name-begins-syntax", "name": "calc"})
    );
}

/// Rule (c): where a use ends by the pair, its body ends at the first unmatched closer, in a string of the foreign language too. The
/// error is then whatever the two readers make of the two halves.
#[test]
fn an_unmatched_closer_ends_the_body_wherever_it_stands() {
    let src = "\
from Sample.Nat use ℕ
from Sample.Arith use syntax ⟦◌⟧

a : ℕ
a = ⟦1 + \"⟧
\"⟧
";
    let c = run(src);
    let e = c.stopped.as_ref().expect("the rest does not lex");
    assert!(
        e.message.finding().contains("no closing quote on its line"),
        "{}",
        e.message.finding()
    );
    let bodies = |line: &str| -> Vec<String> {
        let src = format!("from Sample.Arith use syntax ⟦◌⟧\na = {line}\n");
        let bodies = kinds(&src)
            .into_iter()
            .filter(|t| t.0 == TokKind::SyntaxBody);
        bodies.map(|t| t.1.to_string()).collect()
    };
    assert_eq!(bodies("⟦1 + '⟧'⟧"), ["1 + '"]);
    assert_eq!(bodies("⟦1 + \"⟧ x"), ["1 + \""]);
}

// --------------------------------------------------------------------- what a plug-in gets wrong

/// What a plug-in builds is elaborated where it stands: an ill-typed node is rejected there.
#[test]
fn an_ill_typed_node_is_rejected_at_its_place() {
    let src = "\
from Sample.Nat use ℕ
from Sample.Arith use syntax ⟦◌⟧

abbrev pub a : ℕ
a = ⟦1 + Type⟧

abbrev pub b : ℕ
b = ⟦1⟧
";
    let c = run(src);
    let e = the_error(&c, "a");
    assert_eq!(e.span.text(src), "Type");
    assert_eq!(
        c.decls.iter().find(|d| d.name == "b").unwrap().status,
        Status::Admitted
    );
}

#[test]
fn a_hole_a_refusal_and_a_misuse() {
    let src = "\
from Sample.Nat use ℕ
from Sample.Arith use syntax ⟦◌⟧

abbrev pub holed : ℕ
holed = ⟦1 + ?⟧

abbrev pub refused : ℕ
refused = ⟦1 + oops⟧

abbrev pub misused : ℕ
misused = ⟦alien⟧

abbrev pub unread : ℕ
unread = ⟦1 1⟧

abbrev pub probed : ℕ
probed = {! ⟦alien⟧ !}

abbrev pub within : ℕ
within = ⟦1 + {{! nosuch !}}⟧

abbrev pub fine : ℕ
fine = ⟦1⟧
";
    let c = run(src);
    assert!(c.stopped.is_none(), "{:?}", c.stopped);
    // (a probe survives a scope error of its contents, but none that comes after a use of imported syntax in them: spec §4.7, the
    // limits)
    // (and a probe in a term that a plug-in has antt read is a probe like any other)
    let within = c.decls.iter().find(|d| d.name == "within").unwrap();
    assert_eq!(within.status, Status::HasHoles, "{:?}", within.errors);
    let refusal = (within.goals[0].probe.as_ref()).and_then(|p| p.refusal.as_ref());
    assert_eq!(refusal.expect("it does not fit").kind, EK::Scope);
    let e = the_error(&c, "probed");
    assert_eq!(e.span.text(src), "⟦alien⟧");
    assert!(
        e.message
            .finding()
            .starts_with("the plug-in that builds `⟦◌⟧` misused the surface builder ("),
        "{}",
        e.message.finding()
    );
    let holed = c.decls.iter().find(|d| d.name == "holed").unwrap();
    assert_eq!(holed.status, Status::HasHoles);
    assert_eq!(holed.goals.len(), 1);
    assert_eq!(holed.goals[0].span.text(src), "?");
    let e = the_error(&c, "refused");
    assert_eq!((e.kind.clone(), e.span.text(src)), (EK::Scope, "oops"));
    assert_eq!(e.message.finding(), "the toy does not like `oops`");
    let e = the_error(&c, "misused");
    assert_eq!(e.span.text(src), "⟦alien⟧");
    assert!(
        e.message
            .finding()
            .starts_with("the plug-in that builds `⟦◌⟧` misused the surface builder ("),
        "{}",
        e.message.finding()
    );
    assert!(
        e.message.finding().ends_with(
            "a bug in the plug-in (the toy of antt's tests, version 1), not in this text"
        ),
        "{}",
        e.message.finding()
    );
    assert_eq!(the_error(&c, "unread").span.text(src), "1");
    assert_eq!(
        c.decls.iter().find(|d| d.name == "fine").unwrap().status,
        Status::Admitted
    );
}

/// A plug-in can drop a term that it had antt read. A probe in that term leaves no goal, so nobody judges it, and a note says so.
#[test]
fn a_probe_in_a_term_that_a_plugin_drops_is_said_not_to_be_judged() {
    let src = "\
from Sample.Nat use ℕ
from Sample.Arith use syntax ⟦◌⟧

abbrev pub dropped : ℕ
dropped = ⟦despite {{! nosuch !}} 1⟧
";
    let c = run(src);
    let d = c.decls.iter().find(|d| d.name == "dropped").unwrap();
    assert_eq!(d.status, Status::Admitted, "{:?}", d.errors);
    let [(at, note)] = &d.notes[..] else {
        panic!("one note: {:?}", d.notes)
    };
    assert_eq!(at.text(src), "{! nosuch !}");
    assert_eq!(crate::report::note_kind(note), Some("probe-not-judged"));
    assert!(note.contains("never checked the text here"), "{note}");
}

#[test]
fn a_hole_in_a_term_that_a_plugin_drops_counts_for_nothing() {
    let src = "\
from Sample.Nat use ℕ
from Sample.Arith use syntax ⟦◌⟧

abbrev pub dropped : ℕ × ℕ
dropped = (⟦despite {(?, nosuch)} 1⟧, ?)
";
    let c = run(src);
    let d = c.decls.iter().find(|d| d.name == "dropped").unwrap();
    let ids: Vec<&str> = d.goals.iter().map(|g| g.id.as_str()).collect();
    assert_eq!(ids, ["dropped/?0"]);
}

#[test]
fn what_an_import_from_a_plugins_module_is_refused_for() {
    let stopped = |src: &str| {
        let c = run(src);
        let e = c.stopped.as_ref().expect(src);
        (e.span.text(src).to_string(), e.message.finding())
    };
    let (at, why) = stopped("from Sample.Nope use x\n");
    assert_eq!(
        (at.as_str(), why.as_str()),
        (
            "Sample.Nope",
            "module `Sample.Nope`: the toy has no module `Sample.Nope`; nor is `Nope` a name of module `Sample`, which has no text: the toy has no module `Sample`"
        )
    );
    let (at, why) = stopped("from Sample.Nat use syntax ⟦◌⟧\n");
    assert_eq!(
        (at.as_str(), why.as_str()),
        ("⟦◌⟧", "module `Sample.Nat` exports no syntax")
    );
    let (at, why) = stopped("from Sample.Arith use syntax ⟪◌⟫\n");
    assert_eq!(
        (at.as_str(), why.as_str()),
        (
            "⟪◌⟫",
            "module `Sample.Arith` exports no syntax `⟪◌⟫`: its syntax is `⟦◌⟧`, `⌜◌⌝`, `calc {◌}`, `sum [◌]`, `tot ⟪◌⟫`"
        )
    );
    // marked and exported as ordinary, and the reverse: each is told which it is
    let (at, why) = stopped("from Sample.Ordinary use syntax ⟦◌⟧\n");
    assert_eq!(
        (at.as_str(), why.as_str()),
        (
            "⟦◌⟧",
            "`⟦◌⟧` is an ordinary name that module `Sample.Ordinary` exports, not syntax: bring it in without the word `syntax`"
        )
    );
    let (at, why) = stopped("from Sample.Arith use ⟦◌⟧\n");
    assert_eq!(
        (at.as_str(), why.as_str()),
        (
            "⟦◌⟧",
            "`⟦◌⟧` is syntax that module `Sample.Arith` exports, not an ordinary name: bring it in as `syntax ⟦◌⟧`"
        )
    );
    // a library's module exports no syntax, and no plug-in owns its name
    let (at, why) = stopped("from Lib use syntax ⟦◌⟧\n");
    assert_eq!(at, "Lib");
    assert!(why.starts_with("module `Lib`: this import brings syntax, which only a plug-in's module exports, and no plug-in is registered for `Lib` here"), "{why}");
    let (_, why) = stopped("use Sample.Misshapen\n");
    assert!(
        why.contains("its plug-in declares the syntax export `copy_in`, which cannot name syntax"),
        "{why}"
    );
}

/// The same refusals as data (`crate::matter::scope`): every field that no word prints is asserted. (The words: the test above.)
#[test]
fn what_an_import_of_syntax_is_refused_for_is_data() {
    use crate::matter::Matter;
    use crate::matter::scope::{Came, Finding, Leaf, ToBring};
    let found = |src: &str| {
        let c = run(src);
        let e = c.stopped.as_ref().expect(src);
        match e.message.matter() {
            Some(matter @ Matter::Scope(finding)) => (matter.code(), (**finding).clone()),
            _ => panic!("no matter: {}", e.words()),
        }
    };
    // (the module that it is taken from and the one that was asked are one; a name of syntax is spelled as the line gives it)
    let of = |leaf: &Leaf, module: &str, syntax: bool, whole: Option<&str>| {
        assert_eq!(
            (leaf.taken_from.0.whole(), leaf.taken_from.0.spelled()),
            (Some(module), module)
        );
        assert_eq!(
            (leaf.stood_in.0.whole(), leaf.stood_in.0.spelled()),
            (Some(module), module)
        );
        assert_eq!((leaf.path.spelled(), leaf.renamed.as_ref()), ("⟦◌⟧", None));
        assert_eq!((leaf.name.whole(), leaf.name.spelled()), (whole, "⟦◌⟧"));
        assert_eq!(
            (leaf.syntax, leaf.public, leaf.unfoldable, &leaf.to_bring),
            (syntax, false, false, &Some(ToBring::AnItem))
        );
        assert_eq!(leaf.came, Came::Written);
    };
    let (code, finding) = found("from Sample.Nat use syntax ⟦◌⟧\n");
    let Finding::NoSyntax { leaf } = &finding else {
        panic!("{finding:?}")
    };
    assert_eq!(code, "module-has-no-syntax");
    of(leaf, "Sample.Nat", true, None);
    // (a name of syntax with a word and braces is spelled as it is given: it is no set of names)
    let (_, finding) = found("from Sample.Nat use syntax calc {◌} as tally {◌}\n");
    let Finding::NoSyntax { leaf } = &finding else {
        panic!("{finding:?}")
    };
    assert_eq!(
        (
            leaf.path.spelled(),
            leaf.renamed.as_ref().map(|new| new.spelled()),
            leaf.name.spelled()
        ),
        ("calc {◌}", Some("tally {◌}"), "calc {◌}")
    );
    let (code, finding) = found("from Sample.Ordinary use syntax ⟦◌⟧\n");
    let Finding::NameAsSyntax { leaf } = &finding else {
        panic!("{finding:?}")
    };
    assert_eq!(code, "name-brought-in-as-syntax");
    of(leaf, "Sample.Ordinary", true, Some("Sample.Ordinary.⟦◌⟧"));
    let (code, finding) = found("from Sample.Arith use ⟦◌⟧\n");
    let Finding::SyntaxAsAName { leaf } = &finding else {
        panic!("{finding:?}")
    };
    assert_eq!(code, "syntax-brought-in-as-a-name");
    of(leaf, "Sample.Arith", false, None);
    let (code, finding) = found("from Sample.Arith use syntax ⟪◌⟫\n");
    let Finding::NoSuchSyntax { leaf, has } = &finding else {
        panic!("{finding:?}")
    };
    assert_eq!(code, "module-has-no-such-syntax");
    assert_eq!(
        (leaf.stood_in.0.whole(), leaf.name.spelled(), leaf.syntax),
        (Some("Sample.Arith"), "⟪◌⟫", true)
    );
    let has: Vec<_> = has.iter().map(|s| (s.whole(), s.spelled())).collect();
    assert_eq!(
        has,
        ["⟦◌⟧", "⌜◌⌝", "calc {◌}", "sum [◌]", "tot ⟪◌⟫"].map(|s| (None, s))
    );
    // (of a written line the lexer asks this first: only a leaf that a host gives as data comes so far)
    use crate::session::entry::{Entry, GuestBrings, GuestScope, GuestUse, ImportLine};
    super::with_large_stack(move |stack| {
        let mut resolve =
            WithPlugins::new(behind(Map::default()), toys()).expect("each root is a library");
        let lines = [ImportLine {
            module: "Sample.Arith".to_string(),
            at: Span::default(),
        }];
        let opts = CheckOptions::on(stack);
        let mut entry = Entry::open("Host", &lines, &mut resolve, opts).expect("opens");
        let src = "here Type 0";
        // (what has not the shape of a name of syntax is stated as a name is, unless it holds white space or a bracket)
        for (given, stated) in [("quote", "quote"), ("in", "«in»"), ("calc {x}", "calc {x}")] {
            let scope = GuestScope {
                uses: vec![GuestUse {
                    brings: GuestBrings::Syntax {
                        name: "⟦◌⟧".into(),
                        rename: Some(given.into()),
                    },
                    ..leaves_at("Sample.Arith.{syntax ⟦◌⟧}", Span::new(0, 4)).remove(0)
                }],
                ..GuestScope::default()
            };
            let mut names = crate::names::NameTable::unbranded(src);
            let mut g = entry.builder().group(&[], &[]);
            let refused = (entry.term(&mut names, &mut g, Span::new(5, 11), &scope))
                .expect_err("the new name has not the shape");
            let Some(Matter::Scope(finding)) = refused.message.matter() else {
                panic!("no matter: {}", refused.message)
            };
            let Finding::CannotNameSyntax { leaf, local } = &**finding else {
                panic!("{finding:?}")
            };
            assert_eq!((local.whole(), local.spelled()), (None, stated));
            assert_eq!(
                (
                    leaf.name.spelled(),
                    leaf.renamed.as_ref().map(|new| new.spelled()),
                    leaf.syntax,
                    &leaf.came,
                    leaf.module_at,
                    refused.at
                ),
                (
                    "⟦◌⟧",
                    Some(stated),
                    true,
                    &Came::Written,
                    Span::new(0, 4),
                    Span::new(0, 4)
                )
            );
            assert!(
                (refused.message.to_string()).starts_with(&format!(
                    "`{stated}` cannot name syntax: syntax is named by two delimiters"
                )),
                "{}",
                refused.message
            );
        }
    });
}

const BLAME: &str = "a bug in the plug-in (the toy of antt's tests, version 1), not in this text";

/// An implicit binder of a term that a plug-in makes up has a name that stands in no text, and text finds
/// it by its spelling ([`Scope::given_var`]).
#[test]
fn text_names_an_implicit_binder_that_a_plugin_made_up() {
    let header = "from Sample.Nat use ℕ, zero, suc\nfrom Sample.Arith use syntax ⟦◌⟧\n\nabbrev pub same : ⟦poly⟧\nsame x = x\n\nabbrev pub a : ℕ\n";
    let c = run(&format!("{header}a = same {{A = ℕ}} (suc zero)\n"));
    all_admitted(&c);
    // (the header brings both constructors)
    assert_eq!(value(&c, "a"), numeral_as(1, "suc", "zero"));
    let c = run(&format!("{header}a = same {{B = ℕ}} (suc zero)\n"));
    assert!(
        the_error(&c, "a").message.finding().contains("`B`"),
        "{:?}",
        the_error(&c, "a")
    );
}

/// A body sees nothing of the text around it. A written binder is known by its place, so a variable
/// named at the place of a binder around the use would be that binder.
#[test]
fn a_plugin_reads_and_names_nothing_outside_the_use() {
    for word in ["cap", "peeks", "1 + {⟦cap⟧}", "forged", "1 + forged"] {
        let src = format!(
            "from Sample.Nat use ℕ\nfrom Sample.Arith use syntax ⟦◌⟧\n\nabbrev pub g : ℕ → ℕ\ng = λ n. ⟦{word}⟧\n"
        );
        let c = run(&src);
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        let e = the_error(&c, "g");
        // (the innermost use is the one at fault)
        let open = src.rfind('⟦').unwrap();
        let innermost = &src[open..open + src[open..].find('⟧').unwrap() + '⟧'.len_utf8()];
        assert_eq!(e.span.text(&src), innermost, "{e:?}");
        let said = match word.contains("forged") {
            true => "it mentions a variable from outside this use of the syntax",
            false => "lie outside the use of syntax",
        };
        assert!(
            e.message.finding().contains(said),
            "{}",
            e.message.finding()
        );
        assert!(
            e.message.finding().ends_with(BLAME),
            "{}",
            e.message.finding()
        );
    }
}

/// A variable that a host lends under a word with a `_` is no operator. Under a parameter `max_len` the words `max` and `len` are free, and antt's text cites
/// it bare or in marks.
#[test]
fn a_variable_that_a_host_lends_as_an_atom_is_no_operator() {
    use crate::session::entry::GuestScope;
    let src = "max_len { λ max. «max_len» } { λ max. max_len }";
    let read = |as_an_atom: bool, term: &'static str| {
        as_a_host(src, move |h| {
            let here = Span::new(0, "max_len".len());
            let name = match as_an_atom {
                true => crate::names::Name::atom("max_len").expect("an atom"),
                false => crate::names::Name::read("max_len").expect("the same name"),
            };
            let minted = h.names.name(&name, here).expect("it stands there");
            let var = Var::of(&h.names, minted);
            let scope = GuestScope {
                locals: vec![(name, var)],
                ..Default::default()
            };
            let mut g = h.builder.group(&[], &[]);
            (h.entry)
                .term(&mut h.names, &mut g, place(src, term), &scope)
                .map(|_| ())
                .map_err(|r| r.message.to_string())
        })
    };
    for as_an_atom in [true, false] {
        for term in ["λ max. «max_len»", "«max_len»", "λ max. max_len"] {
            assert_eq!(read(as_an_atom, term), Ok(()), "{term}");
        }
    }
    // a variable and an item that are lent as `copy_in`
    let cited = "copy_in { copy_in } { «copy_in» }";
    for (term, as_a_variable) in [
        ("copy_in }", true),
        ("«copy_in»", true),
        ("copy_in }", false),
        ("«copy_in»", false),
    ] {
        let read = as_a_host(cited, move |h| {
            let here = Span::new(0, "copy_in".len());
            let mut scope = GuestScope::default();
            match as_a_variable {
                true => {
                    let name = h.names.name(&nm("copy_in"), here).expect("a name");
                    (scope.locals).push((nm("copy_in"), Var::of(&h.names, name)));
                }
                false => {
                    let nat = h.entry.imports()[0].1.as_ref().expect("Sample.Nat");
                    let zero = nat.named("zero")[0].global;
                    (scope.globals).push(crate::scope::Import::lent(&nm("copy_in"), zero, None));
                }
            }
            let at = place(cited, term);
            let at = Span::new(
                at.start as usize,
                at.start as usize + term.trim_end_matches(" }").len(),
            );
            let mut g = h.builder.group(&[], &[]);
            (h.entry)
                .term(&mut h.names, &mut g, at, &scope)
                .map(|_| ())
                .map_err(|r| r.message.to_string())
        });
        assert_eq!(read, Ok(()), "{term}, as a variable: {as_a_variable}");
    }
    let mut names = crate::names::NameTable::unbranded(src);
    let atom = crate::names::Name::atom("max_len").expect("an atom");
    // (the atom may stand where antt's notation writes it, too)
    assert!(names.name(&atom, place(src, "«max_len»")).is_ok());
    assert!(crate::names::Name::atom("«max_len»").is_err());
}

/// A written `_` that a host lends to a text under a name: the text reads, and the group that uses it so is refused when it is submitted, as a term, as an operator, as
/// a dimension and as a cofibration. (The session admitted such a group, and the printer, which has no name to write for the binder, stopped at the use.)
#[test]
fn a_written_underscore_that_a_host_lends_is_refused_where_it_is_used() {
    use crate::build::{Blank, LamBind, Level, Lhs};
    use crate::session::entry::GuestScope;
    const SRC: &str = "_ x ⌜ x ⌝ (x = 0) (x ∨ x)";
    for (lent_as, term) in [
        ("x", "x"),
        ("⌜◌⌝", "⌜ x ⌝"),
        ("x", "(x = 0)"),
        ("x", "(x ∨ x)"),
    ] {
        let said = as_a_host(SRC, move |h| {
            let blank = Blank::at(&mut h.names, place(SRC, "_")).expect("a blank");
            let other = Var::generated(&mut h.names, &nm("y"), "the host", place(SRC, "_"));
            let other = other.expect("a hint");
            // (the operator's operand is another variable)
            let locals = match lent_as {
                "x" => vec![(nm("x"), blank.var())],
                _ => vec![(nm("x"), other), (nm(lent_as), blank.var())],
            };
            let scope = GuestScope {
                locals,
                ..Default::default()
            };
            let at = place(SRC, "_");
            let mut g = h.builder.group(&[], &[]);
            let body = (h.entry).term(&mut h.names, &mut g, place(SRC, term), &scope);
            let body = body.expect("the text reads");
            let body = g.lam(vec![LamBind::Anon(blank), LamBind::Name(other)], body, at);
            g.clause(Lhs::Alias, body, Vec::new(), at);
            let ty = g.universe(Level::num(0), at);
            let name = h.names.given(&nm("f"), "the host", at).expect("a name");
            let out = (h.entry).submit(&h.names, &g.function(name, ty).expect("closes"));
            format!("{:?}", out.refused)
        });
        let why = "it uses the variable of a written `_` (`Blank::var`), which nothing can mention";
        assert!(said.contains(why), "{term}: {said}");
    }
}

/// What a host hands over with a term is held before it is used: nothing of it ends the program.
#[test]
fn what_a_host_lends_is_held() {
    use crate::session::entry::GuestScope;
    let src = "here { zero }";
    let refusal = |scope: fn(&mut Host<'static>) -> GuestScope<'static>| {
        as_a_host(src, move |h| {
            let scope = scope(h);
            let mut g = h.builder.group(&[], &[]);
            let r = (h.entry)
                .term(&mut h.names, &mut g, place(src, "zero"), &scope)
                .expect_err("refused");
            let mut found = serde_json::json!({});
            crate::report::matter_json(&mut found, &r.message, &|at| at.text(src).into());
            (
                r.at.text(src).to_string(),
                r.message.to_string(),
                found["matter"].clone(),
            )
        })
    };
    let past = |given: &str, name: &str| serde_json::json!({"code": "variable-of-a-host-past-the-name-table", "given": {"form": given}, "name": {"spelled": name}});
    let (at, why, matter) = refusal(|_| {
        let long = "a b c d e f g h i j k l m n o p q r s t u v w x y z";
        let mut other = crate::names::NameTable::unbranded(long);
        let mut var = None;
        for k in 0..26 {
            var = Some(Var::named(
                &mut other,
                &nm(&long[2 * k..2 * k + 1]),
                Span::new(2 * k, 2 * k + 1),
            ));
        }
        GuestScope {
            locals: vec![(nm("x"), var.expect("26 of them").expect("a name"))],
            ..Default::default()
        }
    });
    assert_eq!(at, "zero");
    let lent = "the variable lent as `x` has a number past the end of the name table that came with the term";
    assert!(why.starts_with(lent), "{why}");
    assert_eq!(matter, past("lent-as", "x"));
    // (that is asked first: what is said of a variable's spelling is reported at the variable's place, which such a one has not)
    let (at, why, matter) = refusal(|_| {
        let mut other = crate::names::NameTable::unbranded("a b c d e f g h");
        let vars = (0..8).map(|k| {
            let at = Span::new(2 * k, 2 * k + 1);
            Var::named(&mut other, &nm(&"a b c d e f g h"[2 * k..2 * k + 1]), at)
        });
        GuestScope {
            uses: super::leaves(&["Sample.Nat.{◌+◌}"]),
            locals: vec![(
                nm("+"),
                vars.last().expect("eight of them").expect("a name"),
            )],
            ..Default::default()
        }
    });
    assert_eq!(at, "zero");
    assert!(
        why.starts_with("the variable lent as `+` has a number past the end"),
        "{why}"
    );
    assert_eq!(matter, past("lent-as", "+"));
    // (so too one that is handed to the plug-ins, which enters no scope)
    let (at, why, matter) = refusal(|_| {
        let mut other = crate::names::NameTable::unbranded("a b c d e f g h");
        let vars = (0..8).map(|k| {
            let at = Span::new(2 * k, 2 * k + 1);
            Var::named(&mut other, &nm(&"a b c d e f g h"[2 * k..2 * k + 1]), at)
        });
        let last = vars.last().expect("eight of them").expect("a name");
        GuestScope {
            handed: vec![("no name".to_string(), last)],
            ..Default::default()
        }
    });
    assert_eq!(at, "zero");
    assert!(
        why.starts_with(
            "the variable handed over under the key `no name` has a number past the end"
        ),
        "{why}"
    );
    assert_eq!(matter, past("handed-over-under-the-key", "no name"));
    for bad in ["", " ", "a b", "a.b.c"] {
        let alias: &'static str = bad;
        let (at, why) = as_a_host(src, move |h| {
            let zero = h.entry.imports()[0]
                .1
                .as_ref()
                .expect("Sample.Nat")
                .named("zero")[0]
                .global;
            let scope = GuestScope {
                globals: vec![crate::scope::Import {
                    own: Default::default(),
                    passes: Default::default(),
                    spelling: alias.into(),
                    global: zero,
                    fixity: None,
                    public: true,
                    unfold: true,
                }],
                ..Default::default()
            };
            let mut g = h.builder.group(&[], &[]);
            let r = (h.entry)
                .term(&mut h.names, &mut g, place(src, "zero"), &scope)
                .expect_err("refused");
            (r.at.text(src).to_string(), r.message.to_string())
        });
        assert_eq!(at, "zero", "{bad:?}: {why}");
        assert!(!why.contains("not in scope"), "{bad:?}: {why}");
    }
}

/// A handle that a plug-in kept from a group of another file is neither placed nor returned, whatever
/// stands at its place in the group in hand: a node of antt's own, under the longer signature, or a node
/// that the plug-in has made since it was called, under the signature that the other file's group has.
/// In the last body the handle's place is the hole's: placed, it would make the hole stand at two places,
/// with one goal for the two.
#[test]
fn a_node_kept_from_another_file_is_refused() {
    let lib = "from Sample.Nat use ℕ\nfrom Sample.Arith use syntax ⟦◌⟧\n\nabbrev pub a : ℕ\na = ⟦keeps⟧\n";
    for (ty, body) in [
        ("ℕ → ℕ → ℕ → ℕ", "⟦kept⟧"),
        ("ℕ → ℕ → ℕ → ℕ", "⟦1 + kept⟧"),
        ("ℕ", "⟦? + kept⟧"),
    ] {
        let src = format!(
            "use Lib\nfrom Sample.Nat use ℕ\nfrom Sample.Arith use syntax ⟦◌⟧\n\nabbrev pub b : {ty}\nb = {body}\n"
        );
        let c = run_with(|| Toy::new(1), &[("Lib", lib)], &src);
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        let e = the_error(&c, "b");
        assert_eq!(e.span.text(&src), body);
        assert!(
            e.message.finding().ends_with(BLAME),
            "{}",
            e.message.finding()
        );
    }
}

/// What a plug-in places or returns is a node that was made since it was called: not one of the same
/// group that it kept from an earlier use.
#[test]
fn a_node_kept_from_an_earlier_use_in_the_same_group_is_refused() {
    for body in ["⟦kept⟧", "⟦1 + kept⟧"] {
        let src = format!(
            "from Sample.Nat use ℕ, ◌+◌\nfrom Sample.Arith use syntax ⟦◌⟧\n\nabbrev pub b : ℕ\nb = ⟦keeps⟧ + {body}\n"
        );
        let c = run(&src);
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        let e = the_error(&c, "b");
        assert_eq!(e.span.text(&src), body);
        assert!(
            e.message.finding().ends_with(BLAME),
            "{}",
            e.message.finding()
        );
    }
}

/// A plug-in is lent the group by `&mut`, so it can leave another in its place: one that it kept from a
/// `fill`, with nodes enough that what it then makes there has a number past the lent group's. antt does
/// not go on in that group. It blames the plug-in at the use, in a file and where a host has antt read a
/// term, and the host is left with a group that does not close. Nor does antt read a term into that
/// group, if the plug-in asks for one before it returns, whether or not it then puts the lent group back.
#[test]
fn a_group_left_in_the_place_of_the_lent_one_is_refused() {
    use crate::names::NameTable;
    use crate::plugin::Filling;
    use crate::session::entry::GuestScope;
    const HOST: &str = "⟦x⟧";
    #[derive(Default)]
    struct Swapper {
        kept: crate::tests::cells::RefCell<Vec<Group<'static>>>,
        /// why the host's `term` was refused, and the words of the misuse that its group then held
        host: crate::tests::cells::RefCell<Option<(String, String)>>,
    }
    impl Plugin for Swapper {
        fn root(&self) -> &str {
            "Sample"
        }
        fn describe(&self) -> String {
            "a plug-in that swaps groups".into()
        }
        fn children(&self, name: &str) -> Option<Vec<crate::session::Child>> {
            Some(crate::session::Child::among(
                ["Sample.Nat", "Sample.Kept", "Sample.Host"],
                name,
            ))
        }
        fn module(&self, name: &str) -> Result<PluginModule, String> {
            let filled = |text: &str, imports: &[&str]| {
                Some(BuiltModule {
                    stretches: vec![crate::plugin::Stretch::at_the_margin(
                        text,
                        crate::span::Handle(0),
                    )],
                    uses: Vec::new(),
                    imports: (imports.iter())
                        .map(|module| crate::plugin::BuiltImport {
                            module: module.to_string(),
                            at: crate::span::Handle(1).into(),
                        })
                        .collect(),
                    ..BuiltModule::default()
                })
            };
            Ok(PluginModule {
                built: match name {
                    "Sample.Nat" => None,
                    "Sample.Kept" => filled("x", &[]),
                    "Sample.Host" => filled(HOST, &["Sample.Kept"]),
                    _ => return Err(format!("no module `{name}`")),
                },
                syntax: match name {
                    "Sample.Kept" => vec!["⟦◌⟧".into()],
                    _ => Vec::new(),
                },
                identity: String::new(),
                keeps_its_imports: false,
            })
        }
        fn build(&self, at: &Bracket<'_>, cx: &mut Scope<'_, '_, '_>) -> Result<Node, Refusal> {
            let kept = self.kept.borrow_mut().pop().expect("one for each use");
            let mut kept = kept.of_any_table();
            std::mem::swap(cx.group(), &mut kept);
            if at.text() == "x" {
                return Ok(cx.group().placeholder(at.whole));
            }
            let read = cx.term(at.body);
            if at.text() == "zero" {
                std::mem::swap(cx.group(), &mut kept);
            }
            read
        }
        fn format(&self, _: &Bracket<'_>, _: &mut FmtScope<'_>) -> Result<String, Refusal> {
            unreachable!("nothing is formatted")
        }
        fn fill<'t>(
            &self,
            name: &str,
            mut m: Filling<'_, 't>,
            mut names: NameTable<'_, 't>,
        ) -> Result<(), Refusal> {
            if name == "Sample.Kept" {
                // (one for the host's use, and one for each of the text's four in each of its two readings)
                for _ in 0..9 {
                    let mut g = m.builder().group(&[], &[]);
                    for _ in 0..8 {
                        let _ = g.placeholder(Span::at(0));
                    }
                    self.kept.borrow_mut().push(g.of_any_table());
                }
                return Ok(());
            }
            let mut g = m.builder().group(&[], &[]);
            let scope = GuestScope {
                uses: super::leaves(&["Sample.Kept.{syntax ⟦◌⟧}"]),
                ..Default::default()
            };
            let read = m.term(&mut names, &mut g, place(HOST, HOST), &scope);
            let refused = read.err().map_or(String::new(), |r| r.message.to_string());
            let misuse = g.misuse().map_or(String::new(), |m| m.to_string());
            *self.host.borrow_mut() = Some((refused, misuse));
            Ok(())
        }
    }
    const BLAMED: &str = "the plug-in that builds `⟦◌⟧` left another group in the place of the one that antt lent it: a bug in the plug-in (a plug-in that swaps groups), not in this text";
    let src = "from Sample.Nat use ℕ, zero, suc\nfrom Sample.Kept use syntax ⟦◌⟧\nuse Sample.Host\n\nabbrev pub a : ℕ\na = ⟦x⟧\n\nabbrev pub b : ℕ\nb = zero\n\nabbrev pub c : ℕ\nc = ⟦suc zero⟧\n\nabbrev pub d : ℕ\nd = ⟦zero⟧\n\nabbrev pub e : ℕ\ne = {! ⟦suc zero⟧ !}\n";
    let (c, host) = super::with_large_stack(move |stack| {
        let swapper = Arc::new(Swapper::default());
        let plugins = Plugins::new(vec![Arc::clone(&swapper) as Arc<dyn Plugin>]).expect("one");
        let mut resolve =
            WithPlugins::new(behind(Map::default()), plugins).expect("each root is a library");
        let checked = check_with(
            src,
            crate::session::TEXT_MODULE,
            &mut resolve,
            CheckOptions::on(stack),
        );
        (checked, swapper.host.take())
    });
    let left = "a plug-in (a plug-in that swaps groups), called for the use of its syntax at bytes 0..7 of the text, left this group in the place of the one that antt lent it, so this group cannot be closed and the front end must begin a new one: a bug in the plug-in, not in the front end";
    assert_eq!(host, Some((BLAMED.to_string(), left.to_string())));
    assert!(c.stopped.is_none(), "{:?}", c.stopped);
    // (`e`: in a probe too. A probe survives no refusal that comes after a use of imported syntax in its contents: the declaration could not go on in
    // the group that the plug-in left)
    for (decl, at) in [("a", "⟦x⟧"), ("c", "⟦suc zero⟧"), ("e", "⟦suc zero⟧")] {
        let e = the_error(&c, decl);
        assert_eq!(e.span.text(src), at);
        assert_eq!(e.message.finding(), BLAMED);
    }
    let e = the_error(&c, "d");
    assert_eq!(e.span.text(src), "zero");
    assert_eq!(
        e.message.finding(),
        "the plug-in put another group in the place of the one that antt lent it, and then asked antt to read a term: a bug in the plug-in (a plug-in that swaps groups), not in this text"
    );
    // (and as data)
    let Some(crate::matter::Matter::Scope(found)) = e.message.matter() else {
        panic!("no matter: {e:?}")
    };
    let crate::matter::scope::Finding::PlugInSwappedTheGroup { plugin } = &**found else {
        panic!("another finding: {found:?}")
    };
    assert_eq!(plugin.spelled(), "a plug-in that swaps groups");
    let b = c.decls.iter().find(|d| d.name == "b").expect("reported");
    assert_eq!(b.status, Status::Admitted, "{:?}", b.errors);
}

/// A use of syntax may stand in a term that another use asks antt for ([`Scope::term`]). If the inner use
/// misuses the builder, it and the use around it are both refused, with the report of the inner one,
/// whatever the outer one makes of the refusal that it is handed. It passes the refusal on; or it drops the
/// refusal, and returns a node that the inner use made after its misuse, which is a placeholder, where antt
/// would solve a `_`; or it drops the refusal, and returns a term of its own. A refusal that is no misuse
/// is the outer use's to drop.
#[test]
fn a_misuse_within_a_use_is_reported_whatever_the_use_around_it_returns() {
    let src = "\
from Sample.Nat use ℕ, zero, suc
from Sample.Arith use syntax ⟦◌⟧

pub data Is : ℕ → Type 0 where
  is : (n : ℕ) → Is n

abbrev pub passed : ℕ
passed = ⟦1 + {⟦alien + 1⟧}⟧

abbrev pub placed : Is zero
placed = is ⟦despite {⟦alien + keeps⟧} kept⟧

abbrev pub replaced : ℕ
replaced = ⟦despite {⟦alien + 2⟧} 1⟧

abbrev pub sound : Is zero
sound = is ⟦despite {⟦1 + keeps⟧} kept⟧

abbrev pub dropped : ℕ
dropped = ⟦despite {⟦oops⟧} 1⟧
";
    let c = run(src);
    assert!(c.stopped.is_none(), "{:?}", c.stopped);
    // where a declaration's first error lies, or else its status
    let came = |decl: &str| {
        let d = c.decls.iter().find(|d| d.name == decl).expect("reported");
        match d.errors.first() {
            Some(e) => e.span.text(src).to_string(),
            None => format!("{:?}", d.status),
        }
    };
    assert_eq!(
        ["passed", "placed", "replaced", "sound", "dropped"].map(came),
        [
            "⟦alien + 1⟧",
            "⟦alien + keeps⟧",
            "⟦alien + 2⟧",
            "Admitted",
            "Admitted"
        ]
    );
    for decl in ["passed", "placed", "replaced"] {
        let said = the_error(&c, decl).message.finding();
        assert!(
            said.starts_with("the plug-in that builds `⟦◌⟧` misused the surface builder (")
                && said.contains("a constructor with no candidates")
                && said.ends_with(BLAME),
            "{decl}: {said}"
        );
    }
    // (the header brings both constructors)
    assert_eq!(value(&c, "dropped"), numeral_as(1, "suc", "zero"));
}

/// The same where a host has antt read the term. [`crate::session::entry::Entry::term`] answers with the
/// report of the use at fault, the misuse is off the host's group, and the host goes on with the group.
#[test]
fn a_misuse_within_a_use_is_reported_to_a_host_whatever_the_use_around_it_returns() {
    use crate::build::{Lhs, MisuseKind};
    use crate::scope::ScopeErrorKind;
    const SRC: &str = "f go { ⟦despite {⟦alien + keeps⟧} kept⟧ } { ⟦despite {⟦300000⟧} 1⟧ } { ⟦despite {⟦panics⟧} alien⟧ } { ⟦despite {⟦1 + keeps⟧} kept⟧ } { ⟦despite {⟦alien⟧} helped⟧ } { ⟦1 + {⟦takes⟧}⟧ } { ℕ }";
    as_a_host(SRC, |h| {
        let scope = crate::session::entry::GuestScope {
            uses: super::leaves(&["Sample.Arith.{syntax ⟦◌⟧}", "Sample.Nat.{ℕ}"]),
            ..Default::default()
        };
        let [f, go] =
            ["f", "go"].map(|word| h.names.name(&nm(word), place(SRC, word)).expect("a name"));
        let at = place(SRC, "go");
        // `go : _ ; go = _`, laid ready for the toy
        let lay_a_helper_ready = |b: &mut crate::build::Builder<'static>| {
            let mut g = b.group(&[], &[]);
            let body = g.placeholder(at);
            g.clause(Lhs::Alias, body, Vec::new(), at);
            let ty = g.placeholder(at);
            let helper = g.where_function(go, ty).expect("closes");
            HELPER.with(|k| k.replace(Some((helper, go))));
        };
        let mut refused = Vec::new();
        let mut g = h.builder.group(&[], &[]);
        for outer in [
            "⟦despite {⟦alien + keeps⟧} kept⟧",
            // a number too large for the host's builder to nest: a limit, and not the plug-in's bug
            "⟦despite {⟦300000⟧} 1⟧",
            // the plug-in catches a panic, which it must let through ([`Plugin::build`]), and then
            // misuses the group itself
            "⟦despite {⟦panics⟧} alien⟧",
        ] {
            let read = (h.entry).term(&mut h.names, &mut g, place(SRC, outer), &scope);
            refused.push((read.err(), g.misuse().cloned()));
        }
        let mut read = |what| {
            (h.entry)
                .term(&mut h.names, &mut g, place(SRC, what), &scope)
                .expect("reads")
        };
        let (ty, body) = (read("ℕ"), read("⟦despite {⟦1 + keeps⟧} kept⟧"));
        g.clause(Lhs::Alias, body, Vec::new(), place(SRC, "f"));
        let closed = g.function(f, ty).map(|g| h.entry.submit(&h.names, &g));
        let went_on = closed.map(|out| out.reports[0].status);
        // the outer use adds a clause to the host's group, which the host closes with no clause of its own
        lay_a_helper_ready(&mut h.builder);
        let mut g = h.builder.group(&[], &[]);
        let outer = place(SRC, "⟦despite {⟦alien⟧} helped⟧");
        let read = (h.entry).term(&mut h.names, &mut g, outer, &scope);
        refused.push((read.err(), g.misuse().cloned()));
        let ty = g.placeholder(at);
        let closed = g.function(f, ty).err().map(|m| m.to_string());
        // the inner use leaves another group in place, which does not close
        lay_a_helper_ready(&mut h.builder);
        SPARE.with(|k| k.replace(vec![h.builder.group(&[], &[])]));
        let mut g = h.builder.group(&[], &[]);
        let read = (h.entry).term(&mut h.names, &mut g, place(SRC, "⟦1 + {⟦takes⟧}⟧"), &scope);
        let kind = g.misuse().map(|m| &m.kind);
        assert!(
            matches!(kind, Some(MisuseKind::LeftByPlugin { .. })),
            "{kind:?}"
        );
        refused.push((read.err(), None));
        // where each refusal lies, and whether the host's group then holds a misuse
        let came: Vec<_> = (refused.iter())
            .map(|(r, m)| (r.as_ref().map(|r| r.at.text(SRC)), m.is_some()))
            .collect();
        assert_eq!(
            came,
            [
                "⟦alien + keeps⟧",
                "⟦300000⟧",
                "⟦despite {⟦panics⟧} alien⟧",
                "⟦alien⟧",
                "⟦takes⟧"
            ]
            .map(|at| (Some(at), false))
        );
        for ((r, _), (why, limit)) in refused.iter().zip([
            ("a constructor with no candidates", false),
            (
                "deep nesting: the term that the plug-in (the toy of antt's tests, version 1) gives for this use of `⟦◌⟧` nests deeper than",
                true,
            ),
            ("a constructor with no candidates", false),
            ("a constructor with no candidates", false),
            ("left another group in the place", false),
        ]) {
            let r = r.as_ref().expect("asked above");
            let said = r.message.to_string();
            assert!(said.contains(why), "{said}");
            assert_eq!(said.ends_with(BLAME), !limit, "{said}");
            assert_eq!(r.kind == ScopeErrorKind::ResourceLimit, limit);
        }
        assert_eq!(went_on, Ok(Status::Admitted));
        let closed = closed.expect("no clause is left");
        assert!(closed.contains("a function with no clause"), "{closed}");
    });
}

/// antt compares the group in place with the one that it lent when a plug-in asks for a term and when
/// `build` returns. A plug-in that moves the group and puts it back between those is not seen.
/// This holds what comes of that. The use is taken or refused by what antt does see,
/// the host goes on with its group, and a later use meets nothing of it. It also holds a guarantee: a misuse
/// of the host's own stays on the host's group. (Without `clean` where antt takes a misuse off, it fails.)
#[test]
fn a_plugin_that_moves_the_lent_group_and_puts_it_back_is_not_seen() {
    use crate::build::{Lhs, MisuseKind};
    const SRC: &str = "f { ⟦2⟧ } { ⟦away back 1⟧ } { ⟦despite {⟦1⟧} away back 1⟧ } { ⟦away despite {⟦1⟧} back 1⟧ } { ⟦away despite {⟦1⟧} back despite {⟦2⟧} 1⟧ } { ⟦despite {⟦away panics⟧} back 1⟧ } { ⟦despite {⟦away despite {⟦1⟧} panics⟧} back 1⟧ } { ⟦despite {⟦away 1⟧} back 1⟧ } { ⟦despite {⟦despite {⟦away despite {⟦1⟧} 1⟧} back 1⟧} 1⟧ } { ⟦despite {⟦alien⟧} away despite {⟦1⟧} back 1⟧ } { ⟦away despite {⟦1⟧} back alien⟧ } { ⟦away (1 + back 2)⟧ }";
    const THE_HOSTS: &str = "a constructor line with no name";
    // Where the refusal lies, what the host's group then holds, whether it closes with a clause of the
    // host's, and whether a later use in a new group is read and that group closes.
    let came = |outer: &'static str, misused_by_the_host: bool| {
        as_a_host(SRC, move |h| {
            let scope = crate::session::entry::GuestScope {
                uses: super::leaves(&["Sample.Arith.{syntax ⟦◌⟧}"]),
                ..Default::default()
            };
            let at = place(SRC, "f");
            let f = h.names.name(&nm("f"), at).expect("a name");
            let closes = |mut g: Group<'static>, body: Node| {
                g.clause(Lhs::Alias, body, Vec::new(), at);
                let ty = g.placeholder(at);
                g.function(f, ty).is_ok()
            };
            SPARE.with(|k| k.replace(vec![h.builder.group(&[], &[])]));
            let mut g = h.builder.group(&[], &[]);
            if misused_by_the_host {
                let ty = g.placeholder(at);
                g.constructor_decl(&[], ty);
            }
            let refused = match (h.entry).term(&mut h.names, &mut g, place(SRC, outer), &scope) {
                Ok(_) => "",
                Err(r) if r.at.text(SRC) == outer => "the use",
                Err(r) => r.at.text(SRC),
            };
            let holds = match g.misuse().map(|m| &m.kind) {
                None => "",
                Some(MisuseKind::WrongShape(why)) => *why,
                Some(_) => "something else",
            };
            let body = g.placeholder(at);
            let closed = closes(g, body);
            let mut later = h.builder.group(&[], &[]);
            let read = (h.entry).term(&mut h.names, &mut later, place(SRC, "⟦2⟧"), &scope);
            (refused, holds, closed, read.is_ok_and(|n| closes(later, n)))
        })
    };
    // antt sees nothing
    let unseen = [
        "⟦2⟧",
        "⟦away back 1⟧",
        "⟦despite {⟦1⟧} away back 1⟧",
        "⟦away despite {⟦1⟧} back 1⟧",
        "⟦away despite {⟦1⟧} back despite {⟦2⟧} 1⟧",
        "⟦despite {⟦away panics⟧} back 1⟧",
        "⟦despite {⟦away despite {⟦1⟧} panics⟧} back 1⟧",
    ];
    // (the text; where it is refused if the host's group is clean, and if the host has misused it)
    let seen = [
        // a use within returns with the other group in place
        ("⟦despite {⟦away 1⟧} back 1⟧", "⟦away 1⟧", "⟦away 1⟧"),
        (
            "⟦despite {⟦despite {⟦away despite {⟦1⟧} 1⟧} back 1⟧} 1⟧",
            "⟦away despite {⟦1⟧} 1⟧",
            "⟦away despite {⟦1⟧} 1⟧",
        ),
        // the plug-in misuses the lent group
        (
            "⟦despite {⟦alien⟧} away despite {⟦1⟧} back 1⟧",
            "⟦alien⟧",
            "",
        ),
        ("⟦away despite {⟦1⟧} back alien⟧", "the use", ""),
        ("⟦away (1 + back 2)⟧", "the use", ""),
    ];
    for (outer, clean, misused) in unseen.map(|outer| (outer, "", "")).into_iter().chain(seen) {
        assert_eq!(
            [came(outer, false), came(outer, true)],
            [(clean, "", true, true), (misused, THE_HOSTS, false, true)],
            "{outer}"
        );
    }
}

/// Where antt refused a term that a plug-in asked for, and the plug-in dropped the refusal, the text is accepted, and antt calls no leaf of its `use` lines
/// unused: what stands behind the refusal went unread, and the plug-in may have left unasked what it would have asked for.
/// `e` stands in a term that the parser refuses; behind a refusal of the scope checker's that ends the reading of the term, a λ that binds one
/// name twice; and in a term that antt does not read, since the plug-in has put another group in the place of the one that it was lent.
/// (The reading ahead of the check goes on past most refusals of the scope checker's, and then nothing is called unused anyway.) The
/// control: with no such term in the use, `e` is called unused. So too where antt refused the plug-in another call of its scope: the end of a stretch
/// of antt's text, or a name.
#[test]
fn nothing_is_called_unused_where_a_plugin_dropped_a_refusal() {
    /// The toy, with a group laid ready for `away` in each reading of the text.
    fn toy() -> Toy {
        let stack = antt_terms::StackBudget::at_thread_entry(64 << 20);
        let spare = || crate::build::Builder::alone(stack).group(&[], &[]);
        SPARE.with(|s| s.replace(vec![spare(), spare()]));
        Toy::new(1)
    }
    let unused = |body: &str| -> Vec<String> {
        let src = format!(
            "from Lib use e\nfrom Sample.Nat use ℕ\nfrom Sample.Arith use syntax ⟦◌⟧\n\nabbrev pub dropped : ℕ\ndropped = {body}\n"
        );
        let lib = "abbrev pub e : Type 1\ne = Type 0\n";
        let c = run_with(toy, &[("Lib", lib)], &src);
        all_admitted(&c);
        assert_eq!(value(&c, "dropped"), numeral(1));
        (c.unused.iter())
            .map(|at| at.text(&src).to_string())
            .collect()
    };
    assert_eq!(unused("⟦1⟧"), ["e"]);
    assert_eq!(unused("⟦away back 1⟧"), ["e"]);
    assert_eq!(unused("⟦despite {e )} 1⟧"), [""; 0]);
    assert_eq!(unused("⟦despite {λ x x. e} 1⟧"), [""; 0]);
    assert_eq!(unused("⟦away despite {e} back 1⟧"), [""; 0]);
    // So for every other call of a scope that can refuse: the end of a stretch of antt's text, and the five that make names. The toy leaves `e` unread
    // each time. Where the call is refused nothing is called unused; where it is accepted, `e` is. (`var` has no accepted row: a binder's
    // spelling may count as a use of a leaf.)
    let warned_after = |calls: &[&'static str]| -> Vec<&'static str> {
        (calls.iter().copied())
            .filter(|call| !unused(&format!("⟦calling {call} {{e}} 1⟧")).is_empty())
            .collect()
    };
    let accepted = [
        "ok-antt",
        "ok-name",
        "ok-atom",
        "ok-generated",
        "ok-given",
        "ok-given_var",
    ];
    assert_eq!(warned_after(&accepted), accepted);
    let refused = [
        "antt-outside",
        "antt-unended",
        "name-outside",
        "name-elsewhere",
        "var",
        "generated",
        "given",
        "given_var",
    ];
    assert_eq!(warned_after(&refused), [""; 0]);
}

/// A limit that a plug-in is told of and drops stops the module at that limit, whichever call of its scope told it. Otherwise the
/// check, which may have more stack left than the reading ahead of it had, reads a path that the reading did not, and antt panics.
///
/// The nest has a path at each level, and is deeper than these stacks allow: the test fails if it is not. At each level the toy asks for the end of
/// the next (`Scope::antt`), has antt read it if it is told, and drops every refusal. Whether `Scope::antt` or `Scope::term` refuses first goes by the
/// bytes that are left, so several stacks are tried, and on one at least it must be `Scope::antt`. The same in a probe's contents.
#[test]
fn a_limit_that_a_plugin_dropped_stops_the_module_at_the_limit() {
    const DEPTH: usize = 700;
    let lib: String = (0..DEPTH)
        .map(|k| format!("abbrev pub e{k} : Type 1\ne{k} = Type 0\n\n"))
        .collect();
    let mut nest = "⟦1⟧".to_string();
    for k in (0..DEPTH).rev() {
        nest = format!("⟦reading {{Lib.e{k} {nest}}} 1⟧");
    }
    for (what, body) in [
        ("a term", nest.clone()),
        ("a probe's contents", format!("{{! {nest} !}}")),
    ] {
        let deep = format!(
            "from Sample.Nat use ℕ\nfrom Sample.Arith use syntax ⟦◌⟧\n\nabbrev pub dropped : ℕ\ndropped = {body}\n"
        );
        let mut told_first = Vec::new();
        for bytes in (0..8).map(|n| (3 << 20) + ((n * 3) << 10)) {
            let files = [
                ("Lib".to_string(), lib.clone()),
                ("Deep".to_string(), deep.clone()),
            ];
            let checked = move || {
                let stack = antt_terms::StackBudget::at_thread_entry(bytes);
                let plugins =
                    Plugins::new(vec![Arc::new(Toy::new(1)) as Arc<dyn Plugin>]).expect("one toy");
                let mut resolve = WithPlugins::new(behind(Map::from_iter(files)), plugins)
                    .expect("each root is a library");
                let c = check_modules(&["Deep".to_string()], &mut resolve, CheckOptions::on(stack))
                    .expect("opens");
                let deep = c
                    .modules
                    .iter()
                    .find(|m| m.name == "Deep")
                    .expect("it was asked for");
                let stopped =
                    (deep.stopped.as_ref()).map(|e| (e.message.finding(), e.at_a_limit()));
                (stopped, deep.verdict(), FIRST_LIMIT.get())
            };
            let thread = std::thread::Builder::new()
                .stack_size(bytes)
                .spawn(checked)
                .expect("a thread");
            let (stopped, verdict, first) = thread.join().unwrap_or_else(|panic| {
                let said = panic.downcast_ref::<String>().map_or("(no words)", |s| s);
                panic!("{what}, on a stack of {bytes} bytes: antt panicked: {said}")
            });
            // (PREMISE: were the nest not too deep for the stack, nothing would stop the module)
            let (said, at_a_limit) = stopped.unwrap_or_else(|| {
                panic!("{what}, on a stack of {bytes} bytes: nothing stopped the module")
            });
            assert!(
                said.starts_with("deep nesting: ") && at_a_limit,
                "{what}, on a stack of {bytes} bytes: a limit: {at_a_limit}: {said}"
            );
            // (in the probe's shape the hole is the author's besides)
            if what == "a term" {
                assert_eq!(
                    verdict,
                    crate::session::Verdict::OutOfStack,
                    "on a stack of {bytes} bytes"
                );
            }
            told_first.push(first);
        }
        assert!(
            told_first.contains(&Some("antt")),
            "PREMISE: {what}: on none of these stacks was `Scope::antt` the first call to tell the toy of a limit, so its mark was not tried: {told_first:?}"
        );
    }
}

/// What a plug-in kept from the `fill` of one module is refused in the `fill` of the next: each filled
/// module has an entry of its own. The two modules have one text, and each `fill` mints the same names in
/// the same order and begins with its first builder's first group. So nothing but whose it is tells what
/// was kept from what the second `fill` makes itself.
#[test]
fn what_was_kept_from_an_earlier_modules_fill_is_refused() {
    use crate::build::{Builder, Lhs, Misuse, Module, WhereFunction};
    use crate::names::NameTable;
    use crate::plugin::Filling;
    use crate::session::entry::Built;
    const TEXT: &str = "a b c d e go n";
    struct Kept {
        node: Node,
        closed: Built<'static>,
        block: Module<'static>,
        helper: WhereFunction<'static>,
        builder: Builder<'static>,
    }
    #[derive(Default)]
    struct Keeper {
        kept: crate::tests::cells::RefCell<Option<Kept>>,
        came: crate::tests::cells::RefCell<Vec<(&'static str, String)>>,
    }
    /// The misuse, or what the module says of the group.
    fn verdict<'t>(
        m: &mut Filling<'_, 't>,
        names: &NameTable<'_, 't>,
        g: Result<Built<'t>, Misuse>,
    ) -> String {
        match g.map(|g| m.submit(names, &g)) {
            Err(misuse) => format!("{:?}", misuse.kind),
            Ok(out) if out.refused.is_some() => "refused".into(),
            Ok(out) => format!(
                "{:?}",
                out.reports.iter().map(|d| d.status).collect::<Vec<_>>()
            ),
        }
    }
    impl Plugin for Keeper {
        fn root(&self) -> &str {
            "Sample"
        }
        fn describe(&self) -> String {
            "a plug-in that keeps what it made".into()
        }
        fn children(&self, name: &str) -> Option<Vec<crate::session::Child>> {
            Some(crate::session::Child::among(
                ["Sample.Nat", "Sample.One", "Sample.Two"],
                name,
            ))
        }
        fn module(&self, name: &str) -> Result<PluginModule, String> {
            let filled = |imports: &[&str]| {
                Some(BuiltModule {
                    stretches: vec![crate::plugin::Stretch::at_the_margin(
                        TEXT,
                        crate::span::Handle(0),
                    )],
                    uses: Vec::new(),
                    imports: (imports.iter())
                        .map(|module| crate::plugin::BuiltImport {
                            module: module.to_string(),
                            at: crate::span::Handle(1).into(),
                        })
                        .collect(),
                    ..BuiltModule::default()
                })
            };
            Ok(PluginModule {
                built: match name {
                    "Sample.Nat" => None,
                    "Sample.One" => filled(&["Sample.Nat"]),
                    "Sample.Two" => filled(&["Sample.Nat", "Sample.One"]),
                    _ => return Err(format!("no module `{name}`")),
                },
                syntax: Vec::new(),
                identity: String::new(),
                keeps_its_imports: false,
            })
        }
        fn build(&self, _: &Bracket<'_>, _: &mut Scope<'_, '_, '_>) -> Result<Node, Refusal> {
            unreachable!("it exports no syntax")
        }
        fn format(&self, _: &Bracket<'_>, _: &mut FmtScope<'_>) -> Result<String, Refusal> {
            unreachable!("it exports no syntax")
        }
        fn fill<'t>(
            &self,
            name: &str,
            mut m: Filling<'_, 't>,
            mut names: NameTable<'_, 't>,
        ) -> Result<(), Refusal> {
            let nat = std::sync::Arc::clone(
                m.import("Sample.Nat")
                    .expect("stated")
                    .as_ref()
                    .expect("loaded"),
            );
            let (nat, zero) = (nat.named("ℕ")[0].global, nat.named("zero")[0].global);
            let at = place(TEXT, "a");
            let [a, b, c, d, e, go] = ["a", "b", "c", "d", "e", "go"]
                .map(|word| names.name(&nm(word), place(TEXT, word)).expect("a name"));
            let n = Var::named(&mut names, &nm("n"), place(TEXT, "n")).expect("a name");
            // a group with the clause `= zero`, and the type `ℕ` to close it with
            let constant = |builder: &mut Builder<'t>, blocks: &[&Module<'t>]| {
                let mut g = builder.group(&[], blocks);
                let body = g.constructor_ref(vec![zero], at);
                g.clause(Lhs::Alias, body, Vec::new(), at);
                let ty = g.global(nat, at);
                (g, ty)
            };
            let mut builder = m.builder();
            let mut first = builder.group(&[], &[]);
            let node = first.constructor_ref(vec![zero], at);
            if name == "Sample.One" {
                let (g, ty) = constant(&mut builder, &[]);
                let closed = g.function(a, ty).expect("closes");
                let mut header = builder.module_group(&[]);
                let param = Bind::Named {
                    name: n,
                    kind: crate::ast::BinderKind::Explicit,
                    ty: header.global(nat, at),
                };
                let block = header.module_header(vec![param], at).expect("closes");
                let (g, ty) = constant(&mut builder, &[]);
                let helper = g.where_function(go, ty).expect("closes");
                *self.kept.borrow_mut() = Some(Kept {
                    node,
                    closed: closed.of_any_table(),
                    block: block.of_any_table(),
                    helper: helper.of_any_table(),
                    builder: builder.of_any_table(),
                });
                return Ok(());
            }
            let kept = self.kept.take().expect("Sample.One was filled first");
            let mut came = Vec::new();
            // (the group in hand has a node of its own at the kept node's place)
            let _ = node;
            first.clause(Lhs::Alias, kept.node, Vec::new(), at);
            let ty = first.global(nat, at);
            came.push(("a node", verdict(&mut m, &names, first.function(b, ty))));
            let closed = kept.closed.of_any_table();
            came.push(("a closed group", verdict(&mut m, &names, Ok(closed))));
            let (g, ty) = constant(&mut builder, &[&kept.block.of_any_table()]);
            came.push(("a block", verdict(&mut m, &names, g.function(c, ty))));
            let mut g = builder.group(&[], &[]);
            let body = g.where_ref(go, at);
            g.clause(Lhs::Alias, body, vec![kept.helper.of_any_table()], at);
            let ty = g.global(nat, at);
            came.push((
                "a where-function",
                verdict(&mut m, &names, g.function(d, ty)),
            ));
            let (g, ty) = constant(&mut kept.builder.of_any_table(), &[]);
            came.push((
                "a group of the kept builder",
                verdict(&mut m, &names, g.function(e, ty)),
            ));
            let (g, ty) = constant(&mut builder, &[]);
            came.push(("its own group", verdict(&mut m, &names, g.function(a, ty))));
            *self.came.borrow_mut() = came;
            Ok(())
        }
    }
    let came = super::with_large_stack(|stack| {
        let keeper = Arc::new(Keeper::default());
        let plugins = Plugins::new(vec![Arc::clone(&keeper) as Arc<dyn Plugin>]).expect("one");
        let mut resolve =
            WithPlugins::new(behind(Map::default()), plugins).expect("each root is a library");
        let _checked = check_with(
            "use Sample.Two\n",
            crate::session::TEXT_MODULE,
            &mut resolve,
            CheckOptions::on(stack),
        );
        keeper.came.take()
    });
    assert_eq!(
        came,
        [
            ("a node", "OtherGroup".to_string()),
            ("a closed group", "refused".to_string()),
            ("a block", "OtherEntry".to_string()),
            ("a where-function", "OtherEntry".to_string()),
            ("a group of the kept builder", "refused".to_string()),
            ("its own group", "[Admitted]".to_string()),
        ]
    );
}

/// A label of a term that a plug-in makes up need not stand in the text.
#[test]
fn a_label_that_stands_nowhere_in_the_text() {
    let c = run(
        "from Sample.Nat use ℕ\nfrom Sample.Labels use syntax ⟦◌⟧\n\nabbrev pub a : ℕ\na = ⟦first + 1⟧\n",
    );
