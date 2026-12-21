













                                panic!("field {f:?}")
                                panic!("side or tube {c:?}")
                                self.scope.push(name);
                            "box" => Tm::Box,
                            "cap" => Tm::Cap,
                            "clam" => Tm::CLam,
                            "ilam" => Tm::ILam,
                            _ => Tm::ExtLam,
                            _ => Tm::HCom,
                            assert_eq!(cx.len(), 3 + usize::from(head == "box"), "{c:?}");
                            f = ts.add(Tm::App(f, xv));
                            fields.push((ts.name(&name), t));
                            if head == "Sg" {
                            let (name, t) = (self.name(&fx[0]), self.tm(&fx[1]));
                            let Sx::List(cx) = c else {
                            let Sx::List(fx) = f else {
                            let xv = self.tm(x);
                            parts.extend(cx[3..].iter().map(|u| self.tm(u)));
                            parts.push(self.bind(&Sx::List(cx[1..3].to_vec())));
                            parts.push(self.tm(&cx[0]));
                            self.tm(&a[0]),
                            self.tm(&a[1]),
                            self.tm(&a[2]),
                            self.tm(&a[3]),
                            }
                            };
                            };
                        );
                        // (vin r A B e u v)
                        // (vproj r A B e t)
                        assert_eq!(a.len(), 5, "(vproj r A B e t)");
                        assert_eq!(a.len(), 6, "(vin r A B e u v)");
                        f
                        for c in &a[4..] {
                        for f in a {
                        for x in a {
                        let (mut fields, outside) = (Vec::new(), self.scope.len());
                        let (p, r) = (self.tm(&a[0]), self.tm(&a[1]));
                        let (r, at, b, e) = (
                        let (r, s) = (self.tm(&a[0]), self.tm(&a[1]));
                        let (r, s) = (self.tm(&a[0]), self.tm(&a[1]));
                        let (r, s) = (self.tm(&a[0]), self.tm(&a[1]));
                        let (x, y) = (self.tm(&a[1]), self.tm(&a[2]));
                        let (x, y, z) = (self.tm(&a[0]), self.tm(&a[1]), self.tm(&a[2]));
                        let args = ts.level_args(&ls);
                        let body = self.under("*", |e| e.tm(&a[1]));
                        let body = self.under("_", |e| e.tm(&a[0]));
                        let body = self.under(&x, |e| e.tm(&a[1]));
                        let body = self.under(&x, |e| e.tm(&rest));
                        let cod = self.under("_", |e| e.tm(&rest));
                        let cod = self.under(&x, |e| e.tm(&a[2]));
                        let d = (self.g.lookup(&n)).unwrap_or_else(|| panic!("no definition {n}"));
                        let dom = self.tm(&a[0]);
                        let dom = self.tm(&a[1]);
                        let f = self.name(&a[1]);
                        let form = if head == "Sg" { Tm::RecTy } else { Tm::Rec };
                        let form = match head {
                        let form = match head {
                        let l = ts.level(self.level(&a[0]));
                        let line = self.bind(&a[2]);
                        let ls: Vec<_> = a[1..].iter().map(|l| ts.level(self.level(l))).collect();
                        let mut f = self.tm(&items[0]);
                        let mut parts: Vec<TmId> = a[..4].iter().map(|x| self.tm(x)).collect();
                        let n = self.name(&a[0]);
                        let p = self.tm(&a[0]);
                        let parts: Vec<TmId> = a.iter().map(|x| self.tm(x)).collect();
                        let parts: Vec<TmId> = a.iter().map(|x| self.tm(x)).collect();
                        let phi = self.tm(&a[0]);
                        let rest = Sx::List([&items[..1], &a[1..]].concat());
                        let rest = Sx::List([&items[..1], &a[1..]].concat());
                        let t = self.tm(&a[0]);
                        let t = self.tm(&a[2]);
                        let t = self.tm(&a[3]);
                        let ty = self.tm(&a[1]);
                        let u = self.under(&x, |e| e.tm(&a[3]));
                        let x = self.name(&a[0]);
                        let x = self.name(&a[0]);
                        let x = self.name(&a[0]);
                        let x = self.name(&a[0]);
                        let x = self.tm(&a[0]);
                        self.scope.truncate(outside);
                        ts.add(form(ts.args(&parts)))
                        ts.add(form(ts.fields(&fields)))
                        ts.add(form(ts.name(&x), body))
                        ts.add(Tm::Coe(r, s, line, t))
                        ts.add(Tm::CofEq(r, s))
                        ts.add(Tm::CofOr(r, s))
                        ts.add(Tm::Def(d, args))
                        ts.add(Tm::InS(x))
                        ts.add(Tm::Lam(ts.name(&x), body))
                        ts.add(Tm::LamP(phi, body))
                        ts.add(Tm::Let(ts.name(&x), ty, t, u))
                        ts.add(Tm::Pi(ts.name("_"), dom, cod))
                        ts.add(Tm::Pi(ts.name(&x), dom, cod))
                        ts.add(Tm::PrfType(p))
                        ts.add(Tm::Proj(t, ts.name(&f)))
                        ts.add(Tm::SubTy(x, y, z))
                        ts.add(Tm::Type(l))
                        ts.add(Tm::V(r, at, b, e))
                        ts.add(Tm::VIn(ts.args(&parts)))
                        ts.add(Tm::VProj(ts.args(&parts)))
                        ts.papp(p, r)
                        ts.pathp(ts.name("_"), body, x, y)
                        }
                        }
                        }
                        };
                        };
                    "->" => {
                    "->" | "lam" if a.len() == 1 => self.tm(&a[0]),
                    "." => {
                    "=" => {
                    "@" => {
                    "box" | "cap" | "hcom" => {
                    "coe" => {
                    "def" => {
                    "ilam" | "clam" | "plam" => {
                    "in_s" => {
                    "lam" => {
                    "lam*" => {
                    "let" => {
                    "or" => {
                    "Path" => {
                    "Pi" => {
                    "Prf" => {
                    "Sg" | "rec" => {
                    "Sub" => {
                    "Type" => {
                    "V" => {
                    "vin" => {
                    "vproj" => {
                    // (a record TYPE's field is bound in the fields after it)
                    // ---- the universe ----
                    // application
                    // both nest to the right: the same form of the parts after the first, down to the last
                    // four parts, then sides (φ z B u), or tubes (φ i t)
                    _ => "",
                    _ => {
                    None => panic!("unbound name {x} (scope {:?})", self.scope),
                    Some(p) => ts.add(Tm::Var(Ix((self.scope.len() - 1 - p) as u32))),
                    Sx::Atom(h) => h.as_str(),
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
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                "*" => ts.add(Tm::Prf),
                "F" => ts.add(Tm::CofType),
                "I" => ts.add(Tm::IType),
                "i0" => ts.add(Tm::I0),
                "i1" => ts.add(Tm::I1),
                let a = &items[1..];
                let head = match &items[0] {
                match head {
                x => match self.scope.iter().rposition(|y| y == x) {
                }
                },
                };
            _ => panic!("expected a name, got {sx:?}"),
            items.push(read_sx(toks, pos));
            None => panic!("unbound level {a} (levels {:?})", self.levels),
            panic!("expected (i A), got {binder:?}")
            Some(p) => Level::param(crate::level::LevelParam(p as u32), 0),
            Sx::Atom(a) => match a.as_str() {
            Sx::Atom(s) => s.clone(),
            Sx::List(items) => {
            }
            },
        "trailing input after position {pos}: {:?}",
        &toks[pos..]
        *pos += 1;
        // (i A)
        assert!(t != ")", "unexpected )");
        assert_eq!(items.len(), 2, "binder {binder:?}");
        g,
        let a = self.name(sx);
        let body = self.under(&x, |e| e.tm(&items[1]));
        let mut items = Vec::new();
        let r = f(self);
        let Sx::List(items) = binder else {
        let ts = self.ts();
        let x = self.name(&items[0]);
        let xn = self.ts().name(&x);
        levels: levels.iter().map(|s| s.to_string()).collect(),
        match self.levels.iter().position(|y| *y == a) {
        match sx {
        match sx {
        pos == toks.len(),
        r
        scope: scope.iter().map(|s| s.to_string()).collect(),
        self.g.terms()
        self.scope.pop();
        self.scope.push(x.to_string());
        self.ts().add(Tm::Bind(xn, body))
        Sx::Atom(t.clone())
        Sx::List(items)
        while toks[*pos] != ")" {
        }
        }
        }
        }
        };
    );
    *pos += 1;
    .tm(&read(src))
    /// `l ::= α`: a level parameter of the enclosing definition.
    /// The enclosing definition's level parameters, by name.
    /// The names bound around the place being read, innermost last.
    /// The session: its arena takes the term, and `(def name …)` is looked up in its table.
    assert!(
    Atom(String),
    Elab {
    fn bind(&mut self, binder: &Sx) -> TmId {
    fn level(&self, sx: &Sx) -> Level {
    fn name(&self, sx: &Sx) -> String {
    fn ts(&self) -> &'g crate::syntax::Terms {
    fn under<T>(&mut self, x: &str, f: impl FnOnce(&mut Self) -> T) -> T {
    g: &'g Globals,
    if t == "(" {
    let mut pos = 0;
    let spaced = src.replace('(', " ( ").replace(')', " ) ");
    let sx = read_sx(&toks, &mut pos);
    let t = &toks[*pos];
    let toks: Vec<String> = tokenize(src);
    levels: Vec<String>,
    List(Vec<Sx>),
    pub(crate) fn tm(&mut self, sx: &Sx) -> TmId {
    scope: Vec<String>,
    spaced.split_whitespace().map(String::from).collect()
    sx
    }
    }
    }
    }
    }
    }
    }
    }
    } else {
#[derive(Debug, Clone)]
// (c) Peter Norvig, 2010-18; See http://norvig.com/lispy.html
// Lispy: Scheme Interpreter in Python 3.3+
// Modified by Anthropic, 2026-12-15
//!
//!
//!
//!     | (= r s) | (or φ ψ) | (Prf φ)
//!     | (coe r s (i A) t) | (hcom r s A cap (φ i t) …)
//!     | (let x A t u)
//!     | (Path A a0 a1) | (plam i t) | (@ p r)                                  -- path spellings
//!     | (Pi x A B) | (-> A B …) | (lam x … t) | (ilam i t) | (clam α t) | (lam* φ t) | (f a b …)
//!     | (Sg (f A) (g B) …) | (rec (f t) …) | (. t f)
//!     | (Sub A φ u) | (in_s t)
//!     | (V r A B e) | (vin r A B e u v) | (vproj r A B e t) | (box r s A a (φ z B u) …) | (cap r s A t (φ i B) …)
//! ```
//! ```text
//! A tiny s-expression notation for kernel terms, in which the built-in prelude (`prelude.rs`) is
//! t ::= x | I | F | * | i0 | i1 | (def name l …) | (Type l)        with l ::= α, a level parameter
//! The reader panics with a word that is none of these and that no binder bears.
//! This file reads the forms that the prelude's text uses and no others:
//! written. (The real textual format lives in `antt-text`.)
/// parameters `levels`.
/// The term that `src` spells, added to the arena of `g`, under the binders `scope` (outermost first) and the level
fn read_sx(toks: &[String], pos: &mut usize) -> Sx {
fn tokenize(src: &str) -> Vec<String> {
impl<'g> Elab<'g> {
pub(crate) enum Sx {
pub(crate) fn read(src: &str) -> Sx {
pub(crate) fn term_with_levels(g: &Globals, levels: &[&str], scope: &[&str], src: &str) -> TmId {
pub(crate) struct Elab<'g> {
use crate::Globals;
use crate::level::Level;
use crate::syntax::{Ix, Tm, TmId};
}
}
}
}
}
}
}
