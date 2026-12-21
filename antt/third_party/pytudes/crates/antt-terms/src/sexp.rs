// Lispy: Scheme Interpreter in Python 3.3+
// (c) Peter Norvig, 2010-18; See http://norvig.com/lispy.html
// Modified by Anthropic, 2026-12-15

//! A tiny s-expression notation for kernel terms, in which the built-in prelude (`prelude.rs`) is
//! written. (The real textual format lives in `antt-text`.)
//!
//! This file reads the forms that the prelude's text uses and no others:
//!
//! ```text
//! t ::= x | I | F | * | i0 | i1 | (def name l …) | (Type l)        with l ::= α, a level parameter
//!     | (Pi x A B) | (-> A B …) | (lam x … t) | (ilam i t) | (clam α t) | (lam* φ t) | (f a b …)
//!     | (let x A t u)
//!     | (Sg (f A) (g B) …) | (rec (f t) …) | (. t f)
//!     | (= r s) | (or φ ψ) | (Prf φ)
//!     | (Path A a0 a1) | (plam i t) | (@ p r)                                  -- path spellings
//!     | (Sub A φ u) | (in_s t)
//!     | (coe r s (i A) t) | (hcom r s A cap (φ i t) …)
//!     | (V r A B e) | (vin r A B e u v) | (vproj r A B e t) | (box r s A a (φ z B u) …) | (cap r s A t (φ i B) …)
//! ```
//!
//! The reader panics with a word that is none of these and that no binder bears.

use crate::Globals;
use crate::level::Level;
use crate::syntax::{Ix, Tm, TmId};

#[derive(Debug, Clone)]
pub(crate) enum Sx {
    Atom(String),
    List(Vec<Sx>),
}

pub(crate) fn read(src: &str) -> Sx {
    let toks: Vec<String> = tokenize(src);
    let mut pos = 0;
    let sx = read_sx(&toks, &mut pos);
    assert!(
        pos == toks.len(),
        "trailing input after position {pos}: {:?}",
        &toks[pos..]
    );
    sx
}

fn tokenize(src: &str) -> Vec<String> {
    let spaced = src.replace('(', " ( ").replace(')', " ) ");
    spaced.split_whitespace().map(String::from).collect()
}

fn read_sx(toks: &[String], pos: &mut usize) -> Sx {
    let t = &toks[*pos];
    *pos += 1;
    if t == "(" {
        let mut items = Vec::new();
        while toks[*pos] != ")" {
            items.push(read_sx(toks, pos));
        }
        *pos += 1;
        Sx::List(items)
    } else {
        assert!(t != ")", "unexpected )");
        Sx::Atom(t.clone())
    }
}

pub(crate) struct Elab<'g> {
    /// The session: its arena takes the term, and `(def name …)` is looked up in its table.
    g: &'g Globals,
    /// The names bound around the place being read, innermost last.
    scope: Vec<String>,
    /// The enclosing definition's level parameters, by name.
    levels: Vec<String>,
}

/// The term that `src` spells, added to the arena of `g`, under the binders `scope` (outermost first) and the level
/// parameters `levels`.
pub(crate) fn term_with_levels(g: &Globals, levels: &[&str], scope: &[&str], src: &str) -> TmId {
    Elab {
        g,
        scope: scope.iter().map(|s| s.to_string()).collect(),
        levels: levels.iter().map(|s| s.to_string()).collect(),
    }
    .tm(&read(src))
}

impl<'g> Elab<'g> {
    fn ts(&self) -> &'g crate::syntax::Terms {
        self.g.terms()
    }

    fn under<T>(&mut self, x: &str, f: impl FnOnce(&mut Self) -> T) -> T {
        self.scope.push(x.to_string());
        let r = f(self);
        self.scope.pop();
        r
    }

    fn name(&self, sx: &Sx) -> String {
        match sx {
            Sx::Atom(s) => s.clone(),
            _ => panic!("expected a name, got {sx:?}"),
        }
    }

    /// `l ::= α`: a level parameter of the enclosing definition.
    fn level(&self, sx: &Sx) -> Level {
        let a = self.name(sx);
        match self.levels.iter().position(|y| *y == a) {
            Some(p) => Level::param(crate::level::LevelParam(p as u32), 0),
            None => panic!("unbound level {a} (levels {:?})", self.levels),
        }
    }

    fn bind(&mut self, binder: &Sx) -> TmId {
        // (i A)
        let Sx::List(items) = binder else {
            panic!("expected (i A), got {binder:?}")
        };
        assert_eq!(items.len(), 2, "binder {binder:?}");
        let x = self.name(&items[0]);
        let body = self.under(&x, |e| e.tm(&items[1]));
        let xn = self.ts().name(&x);
        self.ts().add(Tm::Bind(xn, body))
    }

    pub(crate) fn tm(&mut self, sx: &Sx) -> TmId {
        let ts = self.ts();
        match sx {
            Sx::Atom(a) => match a.as_str() {
                "I" => ts.add(Tm::IType),
                "F" => ts.add(Tm::CofType),
                "*" => ts.add(Tm::Prf),
                "i0" => ts.add(Tm::I0),
                "i1" => ts.add(Tm::I1),
                x => match self.scope.iter().rposition(|y| y == x) {
                    Some(p) => ts.add(Tm::Var(Ix((self.scope.len() - 1 - p) as u32))),
                    None => panic!("unbound name {x} (scope {:?})", self.scope),
                },
            },
            Sx::List(items) => {
                let head = match &items[0] {
                    Sx::Atom(h) => h.as_str(),
                    _ => "",
                };
                let a = &items[1..];
                match head {
                    "def" => {
                        let n = self.name(&a[0]);
                        let d = (self.g.lookup(&n)).unwrap_or_else(|| panic!("no definition {n}"));
                        let ls: Vec<_> = a[1..].iter().map(|l| ts.level(self.level(l))).collect();
                        let args = ts.level_args(&ls);
                        ts.add(Tm::Def(d, args))
                    }
                    "Type" => {
                        let l = ts.level(self.level(&a[0]));
