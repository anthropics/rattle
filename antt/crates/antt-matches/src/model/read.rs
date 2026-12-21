// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A reader of a small part of antt's surface text, for tests: declarations, signatures, clauses and
//! statements in; the model's tables, a [`Function`] with its bodies, and definitions out.
//!
//! It reads the form of the specification's run texts and of the fixtures under
//! `harness/terms/fx`: `data … where` with its constructors; `mod _ (x : A) … where`, whose binders
//! become variables of Γ; a signature `f : T` followed by its clauses. `pub`, `abbrev` and `use` lines
//! say nothing here. A definition whose one clause has variables alone is read as a λ (so a term
//! written by hand, with `elim x as P [ … ]`, J, J' and the derived definitions, is read to a value);
//! any other is handed, as a [`Function`], to the compiler that the test gives. A definition whose
//! type ends in an `Id` and whose body is `refl` is a *statement*, and is held by conversion.
//!
//! It is no elaborator. It infers nothing: an implicit argument that is not written, a `_` in a term,
//! a `where` block, a `let` and a local `elim` with no motive are each an error that says so, and a test skips
//! such a text.
//!
//! **Of the cubical forms it reads:** `𝕀`, `0`, `1`, `𝔽`; a face (`i = 0`, `i = j`, a cofibration variable, `∧`, `∨`,
//! brackets); `[ φ ] → T`; an extension type `(i j : 𝕀) → A [ φ ↦ u | … ]`, its `λ i j. t` and its application
//! `p i j`; a path constructor `c : … (i : 𝕀) → X [ φ ↦ u | … ]`, applied, as a pattern and as a case; a cubical
//! subtype `A [ φ ↦ u | … ]`, whose elements go in and out unwritten.

use std::collections::HashMap;
use std::rc::Rc;

use super::{ConId, ElimNode, Face, M, Model, Node, Prim, SortId, Term, Val, VarId, prelude};
use crate::sem::{Ask, Check, JForm, Leaf, Typed};
use crate::state::Nodes;
use crate::text::{
    Body, Call, CallArg, CallId, Clause, ClauseId, Function, FunctionId, Named, Pat, PatVar,
    Plicity,
};
use crate::why::Failed;

/// What the reader gives back: what it was to read, or why it could not.
pub type Read<R> = Result<R, String>;

// ---------------------------------------------------------------------------------------------
// The text as a tree
// ---------------------------------------------------------------------------------------------

/// A term as it is written.
#[derive(Clone, Debug)]
enum Sx {
    Name(String),
    Blank,
    Type(u8),
    /// An application: the head, and each argument with whether it stands in braces.
    App(Box<Sx>, Vec<(bool, Sx)>),
    Lam(Vec<String>, Box<Sx>),
    /// `(x y : A) {z : B} → C`: each binder with its name, how it is written and its type.
    Pi(Vec<(String, Plicity, Sx)>, Box<Sx>),
    /// `A × B`, `(x : A) × B x`: each field with its name, if it has one.
    Sigma(Vec<(Option<String>, Sx)>),
    Tuple(Vec<Sx>),
    Proj(Box<Sx>, usize),
    /// `elim e as P [ c x (y → h) ↦ t | … ]`; the motive is missing at the forms that are not read.
    Elim(Box<Sx>, Option<Box<Sx>>, Vec<(Sx, Sx)>),
    /// `{x = p}` in a pattern or among a call's arguments.
    NamedArg(String, Box<Sx>),
    /// A call of the function that is being defined, once [`mark_calls`] has numbered it.
    Call(u32, Vec<(bool, Sx)>),
    /// `A [ φ ↦ u | … ]`: a cubical subtype; right under binders `(ī : 𝕀) →`, and in no brackets of its own, an
    /// extension type's family with its boundary. The last part says whether it stands in brackets.
    Restricted(Box<Sx>, Vec<(Fx, Sx)>, bool),
    /// `[ φ ]`.
    Proofs(Fx),
}

/// A face as it is written.
#[derive(Clone, Debug)]
enum Fx {
    /// `r = s`.
    Eq(String, String),
    /// A cofibration variable.
    Var(String),
    And(Vec<Fx>),
    Or(Vec<Fx>),
}

fn tokens(text: &str) -> Vec<String> {
    let mut out = Vec::new();
    for line in text.lines() {
        let line = line.split("--").next().unwrap_or("");
        let mut word = String::new();
        let flush = |word: &mut String, out: &mut Vec<String>| {
            if word.is_empty() {
                return;
            }
            // `λ x y. t`: the dot that ends the binders clings to the last of them
            match word.strip_suffix('.') {
                Some(stem) if !stem.is_empty() => {
                    out.push(stem.to_owned());
                    out.push(".".to_owned());
                }
                // `p.0.1`: each numbered field is a token
                _ => {
                    let numbered = |k: &str| !k.is_empty() && k.bytes().all(|b| b.is_ascii_digit());
                    let mut fields: Vec<&str> =
                        word.rsplit('.').take_while(|k| numbered(k)).collect();
                    fields.truncate(word.matches('.').count());
                    let stem = word.len() - fields.iter().map(|k| k.len() + 1).sum::<usize>();
                    out.extend((stem > 0).then(|| word[..stem].to_owned()));
                    out.extend(fields.iter().rev().map(|k| format!(".{k}")));
                }
            }
            word.clear();
        };
        for ch in line.chars() {
            match ch {
                c if c.is_whitespace() => flush(&mut word, &mut out),
                '(' | ')' | '{' | '}' | '[' | ']' | ',' | '|' | 'λ' => {
                    flush(&mut word, &mut out);
                    out.push(ch.to_string());
                }
                c => word.push(c),
            }
        }
        flush(&mut word, &mut out);
    }
    out
}

struct Parser {
    toks: Vec<String>,
    at: usize,
}

const CLOSERS: [&str; 15] = [
    ")", "}", "]", ",", "|", "→", "↦", "=", ":", "×", ".", "as", "where", "∧", "∨",
];

impl Parser {
    fn new(text: &str) -> Parser {
        Parser {
            toks: tokens(text),
            at: 0,
        }
    }

    fn peek(&self) -> Option<&str> {
        self.toks.get(self.at).map(String::as_str)
    }

    fn eat(&mut self, tok: &str) -> bool {
        let yes = self.peek() == Some(tok);
        self.at += usize::from(yes);
        yes
    }

    fn expect(&mut self, tok: &str) -> Read<()> {
        if self.eat(tok) {
            return Ok(());
        }
        Err(format!(
            "expected `{tok}`, found `{}`",
            self.peek().unwrap_or("the end")
        ))
    }

    fn next(&mut self) -> Read<String> {
        let tok = self
            .toks
            .get(self.at)
            .cloned()
            .ok_or("the text ends too soon")?;
        self.at += 1;
        Ok(tok)
    }

    /// `(x y : A)` or `{x y : A}`, if that is what stands here.
    fn binder_group(&mut self) -> Read<Option<Vec<(String, Plicity, Sx)>>> {
        let (close, plicity) = match self.peek() {
            Some("(") => (")", Plicity::Explicit),
            Some("{") => ("}", Plicity::Implicit),
            _ => return Ok(None),
        };
        let mut k = self.at + 1;
        while self
            .toks
            .get(k)
            .is_some_and(|t| !CLOSERS.contains(&t.as_str()) && t != "(" && t != "{")
        {
            k += 1;
        }
        if k == self.at + 1 || self.toks.get(k).map(String::as_str) != Some(":") {
            return Ok(None);
        }
        let names = self.toks[self.at + 1..k].to_vec();
        self.at = k + 1;
        let ty = self.term()?;
        self.expect(close)?;
        Ok(Some(
            names
                .into_iter()
                .map(|n| (n, plicity, ty.clone()))
                .collect(),
        ))
    }

    /// `φ ∨ ψ`, `φ ∧ ψ`, `(φ)`, `r = s`, a cofibration variable.
    fn face(&mut self) -> Read<Fx> {
        let mut parts = vec![self.conjunction()?];
        while self.eat("∨") {
            parts.push(self.conjunction()?);
        }
        Ok(if parts.len() == 1 {
            parts.remove(0)
        } else {
            Fx::Or(parts)
        })
    }

    fn conjunction(&mut self) -> Read<Fx> {
        let mut parts = vec![self.face_atom()?];
        while self.eat("∧") {
            parts.push(self.face_atom()?);
        }
        Ok(if parts.len() == 1 {
            parts.remove(0)
        } else {
            Fx::And(parts)
        })
    }

    fn face_atom(&mut self) -> Read<Fx> {
        if self.eat("(") {
            let face = self.face()?;
            self.expect(")")?;
            return Ok(face);
        }
        let first = self.next()?;
        Ok(if self.eat("=") {
            Fx::Eq(first, self.next()?)
        } else {
            Fx::Var(first)
        })
    }

    /// What follows a type: `[ φ ↦ u | … ]`, if that stands here.
    fn restricted(&mut self, ty: Sx) -> Read<Sx> {
        if !self.eat("[") {
            return Ok(ty);
        }
        let mut rows = Vec::new();
        while !self.eat("]") {
            self.eat("|");
            let face = self.face()?;
            self.expect("↦")?;
            rows.push((face, self.term()?));
        }
        Ok(Sx::Restricted(Box::new(ty), rows, false))
    }

    fn term(&mut self) -> Read<Sx> {
        if self.eat("[") {
            let face = self.face()?;
            self.expect("]")?;
            let proofs = Sx::Proofs(face);
            if self.eat("→") {
                let binder = ("_".to_owned(), Plicity::Constraint, proofs);
                return Ok(Sx::Pi(vec![binder], Box::new(self.term()?)));
            }
            return Ok(proofs);
        }
        if self.eat("λ") {
            let mut names = Vec::new();
            while !self.eat(".") {
                names.push(self.next()?);
            }
            return Ok(Sx::Lam(names, Box::new(self.term()?)));
        }
        let start = self.at;
        let mut binders = Vec::new();
        while let Some(group) = self.binder_group()? {
            binders.extend(group);
        }
        if !binders.is_empty() {
            if self.eat("→") {
                return Ok(Sx::Pi(binders, Box::new(self.term()?)));
            }
            if binders.len() == 1 && self.eat("×") {
                let (name, _, ty) = binders.remove(0);
                return self.sigma(vec![(Some(name), ty)]);
            }
            self.at = start; // it was no binder after all
        }
        let first = self.application()?;
        let first = self.restricted(first)?;
        if self.eat("→") {
            let binder = ("_".to_owned(), Plicity::Explicit, first);
            return Ok(Sx::Pi(vec![binder], Box::new(self.term()?)));
        }
        if self.eat("×") {
            return self.sigma(vec![(None, first)]);
        }
        Ok(first)
    }

    /// After the first field and its `×`: the × type; and, since × binds tighter than →, the function
    /// type from it if an arrow follows.
    fn sigma(&mut self, mut fields: Vec<(Option<String>, Sx)>) -> Read<Sx> {
        self.sigma_rest(&mut fields)?;
        let sigma = Sx::Sigma(fields);
        if self.eat("→") {
            let binder = ("_".to_owned(), Plicity::Explicit, sigma);
            return Ok(Sx::Pi(vec![binder], Box::new(self.term()?)));
        }
        Ok(sigma)
    }

    /// What follows a `×`: the later fields, flat (`A × B × C` is one record of three fields).
    fn sigma_rest(&mut self, fields: &mut Vec<(Option<String>, Sx)>) -> Read<()> {
        loop {
            let start = self.at;
            match self.binder_group()? {
                Some(mut group) if group.len() == 1 && self.peek() == Some("×") => {
                    let (name, _, ty) = group.remove(0);
                    fields.push((Some(name), ty));
                }
                _ => {
                    self.at = start;
                    fields.push((None, self.application()?));
                }
            }
            if !self.eat("×") {
                return Ok(());
            }
        }
    }

    fn application(&mut self) -> Read<Sx> {
        let head = self.atom()?;
        let mut args = Vec::new();
        loop {
            match self.peek() {
                None => break,
                Some("{") => {
                    self.at += 1;
                    let arg = self.braced()?;
                    args.push((true, arg));
                }
                Some(t) if CLOSERS.contains(&t) || t == "[" => break,
                Some(_) => args.push((false, self.atom()?)),
            }
        }
        Ok(if args.is_empty() {
            head
        } else {
            Sx::App(Box::new(head), args)
        })
    }

    /// After a `{`: `x = t }` or `t }`.
    fn braced(&mut self) -> Read<Sx> {
        if self.toks.get(self.at + 1).map(String::as_str) == Some("=") {
            let name = self.next()?;
            self.at += 1;
            let t = self.term()?;
            self.expect("}")?;
            return Ok(Sx::NamedArg(name, Box::new(t)));
        }
        let t = self.term()?;
        self.expect("}")?;
        Ok(t)
    }

    fn atom(&mut self) -> Read<Sx> {
        let tok = self.next()?;
        let mut sx = match tok.as_str() {
            "(" => {
                let first = self.term()?;
                let mut parts = vec![first];
                while self.eat(",") {
                    parts.push(self.term()?);
                }
                self.expect(")")?;
                match (parts.len(), parts.remove(0)) {
                    (1, Sx::Restricted(ty, rows, _)) => Sx::Restricted(ty, rows, true),
                    (1, one) => one,
                    (_, first) => {
                        parts.insert(0, first);
                        Sx::Tuple(parts)
                    }
                }
            }
            "_" => Sx::Blank,
            "record"
                if self.peek() == Some("{")
                    && self.toks.get(self.at + 1).is_some_and(|t| t == "}") =>
            {
                self.at += 2;
                Sx::Tuple(Vec::new())
            }
            "Type" => Sx::Type(self.next()?.parse().map_err(|_| "a level is a number")?),
            "elim" => {
                let scrutinee = if self.peek() == Some("[") {
                    Sx::Blank
                } else {
                    self.atom()?
                };
                let motive = if self.eat("as") {
                    Some(Box::new(self.atom()?))
                } else {
                    None
                };
                self.expect("[")?;
                let mut cases = Vec::new();
                while !self.eat("]") {
                    self.eat("|");
                    let pattern = self.application()?;
                    self.expect("↦")?;
                    cases.push((pattern, self.term()?));
                }
                Sx::Elim(Box::new(scrutinee), motive, cases)
            }
            t if CLOSERS.contains(&t) || t == "[" => {
                return Err(format!("a term cannot begin with `{t}`"));
            }
            _ => Sx::Name(tok),
        };
        while let Some(k) = self
            .peek()
            .and_then(|t| t.strip_prefix('.'))
            .and_then(|k| k.parse().ok())
        {
            self.at += 1;
            sx = Sx::Proj(Box::new(sx), k);
        }
        Ok(sx)
    }
}

// ---------------------------------------------------------------------------------------------
// From the tree to the model's values
// ---------------------------------------------------------------------------------------------

/// How a test serves a call: [`crate::rec::serve`], or a stand-in for it. The last argument is t̄, the
/// values that a part `z t̄` of an infinitary field is applied to.
pub type Serve = Rc<
    dyn Fn(
        &mut Model,
        &Nodes<M>,
        &Call<M>,
        &[Typed<Val>],
        &[Typed<Val>],
    ) -> Ask<Result<Rc<Term>, Failed<M, ()>>>,
>;

/// A name that stands for a value: a variable of Γ, or a definition.
#[derive(Clone)]
struct Global {
    value: Val,
    ty: Val,
    binders: Vec<(String, Plicity)>,
}

/// The names that a text has declared so far.
#[derive(Clone, Default)]
pub struct Names {
    sorts: HashMap<String, SortId>,
    cons: HashMap<String, Vec<ConId>>,
    globals: HashMap<String, Global>,
}

/// What a body is read in: the leaf's handle, and the function's calls.
struct AtALeaf<'a> {
    nodes: &'a Nodes<M>,
    calls: &'a [Call<M>],
    members: &'a [MemberInfo],
    serve: &'a Serve,
}

/// What a call needs to know of the function that it calls: the function itself, or a member of its
/// `mutual` block.
#[derive(Clone)]
struct MemberInfo {
    name: String,
    ty: Val,
    binders: Vec<(String, Plicity)>,
    /// How many explicit patterns its clauses write, and how many columns that makes (3.8).
    explicit: usize,
    columns: usize,
}

struct Cx<'a> {
    names: &'a Names,
    locals: Vec<(String, Val, Option<Val>)>,
    leaf: Option<AtALeaf<'a>>,
}

fn ran<R>(answer: Ask<R>) -> Read<R> {
    answer.map_err(|_| "a judgment stopped".to_owned())
}

fn is_a_level(braced: bool, sx: &Sx) -> bool {
    braced && matches!(sx, Sx::Name(n) if n.parse::<u8>().is_ok())
}

fn pi_parts(m: &Model, ty: Option<Val>) -> Option<(Val, VarId, Val)> {
    match *m.node(ty?) {
        Node::Pi { dom, var, cod } => Some((dom, var, cod)),
        _ => None,
    }
}

/// What a type binds first, an extension type's first dimension among it: the binder's type, its variable,
/// and what is left. (What is left of an extension type of several dimensions is that type over the rest of
/// them: no type of antt's, and good enough to walk a spine along.)
fn binder_parts(m: &mut Model, ty: Option<Val>) -> Option<(Val, VarId, Val)> {
    match m.node(ty?).clone() {
        Node::Pi { dom, var, cod } => Some((dom, var, cod)),
        Node::Ext {
            mut dims,
            family,
            faces,
        } => {
            let first = dims.remove(0);
            let rest = if dims.is_empty() {
                family
            } else {
                m.ext_value(dims, family, faces)
            };
            Some((m.interval(), first, rest))
        }
        _ => None,
    }
}

/// `f` at values, along its type: an extension type takes all its dimensions at once.
fn app_along(m: &mut Model, mut f: Val, mut ty: Val, values: &[Val]) -> Read<Val> {
    let mut k = 0;
    while k < values.len() {
        match m.node(ty).clone() {
            Node::Ext { dims, family, .. } if k + dims.len() <= values.len() => {
                let at = &values[k..k + dims.len()];
                f = ran(m.ext_app_value(f, at))?;
                let map: Vec<(VarId, Val)> = dims.iter().copied().zip(at.iter().copied()).collect();
                ty = ran(m.subst(family, &map))?;
                k += dims.len();
            }
            Node::Ext { .. } => {
                return Err("an extension type takes all its dimensions at once".to_owned());
            }
            Node::Pi { var, cod, .. } => {
                f = ran(m.app_value(f, values[k]))?;
                ty = ran(m.subst(cod, &[(var, values[k])]))?;
                k += 1;
            }
            _ => {
                f = ran(m.app_value(f, values[k]))?;
                k += 1;
            }
        }
    }
    Ok(f)
}

fn face(m: &mut Model, cx: &mut Cx, fx: &Fx) -> Read<Face> {
    Ok(match fx {
        Fx::Eq(r, s) => {
            let interval = m.interval();
            let r = check(m, cx, &Sx::Name(r.clone()), Some(interval))?;
            let s = check(m, cx, &Sx::Name(s.clone()), Some(interval))?;
            m.face_eq(r, s)
        }
        Fx::Var(phi) => {
            let cofibrations = m.cofibrations();
            let phi = check(m, cx, &Sx::Name(phi.clone()), Some(cofibrations))?;
            m.face_of(phi)
        }
        Fx::And(parts) => {
            let parts = parts
                .iter()
                .map(|p| face(m, cx, p))
                .collect::<Read<Vec<_>>>()?;
            m.face_and(&parts)
        }
        Fx::Or(parts) => {
            let parts = parts
                .iter()
                .map(|p| face(m, cx, p))
                .collect::<Read<Vec<_>>>()?;
            m.face_or(&parts)
        }
    })
}

fn is_the_interval(sx: &Sx) -> bool {
    matches!(sx, Sx::Name(n) if n == "𝕀")
}

/// A term at the type that is expected. **What the surface text does not write is put in here:** an element of
/// `A [ φ ↦ u ]` where an `A` is wanted is taken out of the subtype, and an `A` where the subtype is wanted is put in.
/// (No boundary is checked: the reader is no elaborator.)
fn check(m: &mut Model, cx: &mut Cx, sx: &Sx, expected: Option<Val>) -> Read<Val> {
    let beneath = match expected.map(|ty| m.node(ty)) {
        Some(Node::Sub { ty, .. }) => Some(*ty),
        _ => None,
    };
    let value = check_as_written(m, cx, sx, beneath.or(expected))?;
    let at_a_subtype = match ran(m.type_of_neutral(value))? {
        Some(ty) => matches!(m.node(ty), Node::Sub { .. }),
        None => matches!(m.node(value), Node::InS(_)),
    };
    Ok(match (beneath.is_some(), at_a_subtype) {
        (true, false) => m.put(Node::InS(value)),
        (false, true) if expected.is_some() => ran(m.out_value(value))?,
        _ => value,
    })
}

fn check_as_written(m: &mut Model, cx: &mut Cx, sx: &Sx, expected: Option<Val>) -> Read<Val> {
    match sx {
        Sx::Type(l) => Ok(m.universe_value(*l)),
        Sx::Proofs(fx) => {
            let face = face(m, cx, fx)?;
            Ok(m.proofs(face))
        }
        Sx::Restricted(ty, rows, _) => {
            let ty = check(m, cx, ty, None)?;
            let mut faces = Vec::new();
            for (fx, value) in rows {
                faces.push((face(m, cx, fx)?, check(m, cx, value, Some(ty))?));
            }
            Ok(m.sub_value(ty, faces))
        }
        // `λ ī. t` at an extension type binds all its dimensions
        Sx::Lam(names, body) if matches!(expected.map(|ty| m.node(ty)), Some(Node::Ext { .. })) => {
            let Some(Node::Ext { dims, family, .. }) = expected.map(|ty| m.node(ty).clone()) else {
                unreachable!("just asked")
            };
            if names.len() < dims.len() {
                return Err("a λ at an extension type binds all its dimensions".to_owned());
            }
            let (interval, depth) = (m.interval(), cx.locals.len());
            let (mut vars, mut map) = (Vec::new(), Vec::new());
            for (name, i) in names.iter().zip(&dims) {
                let (x, x_value) = m.generic(name, interval);
                cx.locals.push((name.clone(), x_value, Some(interval)));
                vars.push(x);
                map.push((*i, x_value));
            }
            let family = ran(m.subst(family, &map))?;
            let rest = &names[dims.len()..];
            let inner = if rest.is_empty() {
                check(m, cx, body, Some(family))
            } else {
                check(m, cx, &Sx::Lam(rest.to_vec(), body.clone()), Some(family))
            };
            cx.locals.truncate(depth);
            Ok(m.ext_lam_value(vars, inner?))
        }
        Sx::Blank => Err("a `_` in a term: the reader infers nothing".to_owned()),
        Sx::Name(_) => applied(m, cx, sx, &[], expected),
        Sx::App(head, args) => applied(m, cx, head, args, expected),
        Sx::Lam(names, body) => {
            let (name, rest) = names.split_first().ok_or("a λ binds something")?;
            let parts = pi_parts(m, expected);
            let dom = parts.map_or_else(|| m.universe_value(0), |p| p.0);
            let (x, x_value) = m.generic(name, dom);
            let cod = match parts {
                Some((_, var, cod)) => Some(ran(m.subst(cod, &[(var, x_value)]))?),
                None => None,
            };
            cx.locals.push((name.clone(), x_value, Some(dom)));
            let inner = if rest.is_empty() {
                check(m, cx, body, cod)
            } else {
                check(m, cx, &Sx::Lam(rest.to_vec(), body.clone()), cod)
            };
            cx.locals.pop();
            Ok(m.lam_value(x, inner?))
        }
        Sx::Pi(binders, cod) => {
            let depth = cx.locals.len();
            let mut vars = Vec::new();
            for (name, _, ty) in binders {
                let ty = check(m, cx, ty, None)?;
                let (x, x_value) = m.generic(name, ty);
                cx.locals.push((name.clone(), x_value, Some(ty)));
                vars.push(x);
            }
            // `… (ī : 𝕀) → A [ φ ↦ u | … ]`: the binders at 𝕀 that stand last are the extension type's own
            let cod = match &**cod {
                Sx::Restricted(family, rows, false)
                    if binders.last().is_some_and(|b| is_the_interval(&b.2)) =>
                {
                    let own = binders
                        .iter()
                        .rev()
                        .take_while(|b| is_the_interval(&b.2))
                        .count();
                    let dims = vars.split_off(vars.len() - own);
                    (|| {
                        let family = check(m, cx, family, None)?;
                        let mut faces = Vec::new();
                        for (fx, value) in rows {
                            faces.push((face(m, cx, fx)?, check(m, cx, value, Some(family))?));
                        }
                        Ok(m.ext_value(dims, family, faces))
                    })()
                }
                cod => check(m, cx, cod, None),
            };
            cx.locals.truncate(depth);
            Ok(vars
                .into_iter()
                .rev()
                .fold(cod?, |cod, x| m.pi_value(x, cod)))
        }
        Sx::Sigma(fields) => {
            let depth = cx.locals.len();
            let mut out = Vec::new();
            for (name, ty) in fields {
                let ty = check(m, cx, ty, None)?;
                let name = name.clone().unwrap_or_else(|| "_".to_owned());
                let (x, x_value) = m.generic(&name, ty);
                cx.locals.push((name, x_value, Some(ty)));
                out.push((x, ty));
            }
            cx.locals.truncate(depth);
            Ok(m.put(Node::Sigma(out)))
        }
        Sx::Tuple(parts) => {
            let mut values = Vec::new();
            for part in parts {
                let ty = match expected.map(|ty| m.node(ty).clone()) {
                    Some(Node::Sigma(fields)) if values.len() < fields.len() => {
                        Some(ran(m.sigma_field(&fields, &values))?)
                    }
                    Some(Node::Record(r, ps)) => {
                        let base = m.params_of_record(r, &ps);
                        let tele = m.records[r.0 as usize].fields.clone();
                        Some(ran(m.entry_type(&tele, &base, &values))?)
                    }
                    _ => None,
                };
                values.push(check(m, cx, part, ty)?);
            }
            Ok(m.tuple_value(values))
        }
        Sx::Proj(of, k) => {
            let of = check(m, cx, of, None)?;
            Ok(m.proj_value(of, *k))
        }
        Sx::Elim(scrutinee, Some(motive), cases) => eliminator(m, cx, scrutinee, motive, cases),
        Sx::Elim(_, None, _) => Err("a local `elim` with no motive".to_owned()),
        Sx::NamedArg(..) => Err("`{x = t}` where no constructor takes it".to_owned()),
        Sx::Call(id, args) => call(m, cx, *id, args, expected),
    }
}

/// Values for arguments, along the head's type as far as it is known. Nothing is implicit here.
fn apply_to(
    m: &mut Model,
    cx: &mut Cx,
    mut f: Val,
    mut ty: Option<Val>,
    args: &[(bool, Sx)],
) -> Read<Val> {
    let written: Vec<&Sx> = (args.iter().filter(|(b, a)| !is_a_level(*b, a)))
        .map(|a| &a.1)
        .collect();
    let mut k = 0;
    while k < written.len() {
        // an extension type takes all its dimensions at once
        if let Some(Node::Ext { dims, family, .. }) = ty.map(|ty| m.node(ty).clone()) {
            if k + dims.len() > written.len() {
                return Err("an extension type takes all its dimensions at once".to_owned());
            }
            let interval = m.interval();
            let mut at = Vec::new();
            for arg in &written[k..k + dims.len()] {
                at.push(check(m, cx, arg, Some(interval))?);
            }
            f = ran(m.ext_app_value(f, &at))?;
            let map: Vec<(VarId, Val)> = dims.iter().copied().zip(at).collect();
            ty = Some(ran(m.subst(family, &map))?);
            k += dims.len();
            continue;
        }
        let parts = pi_parts(m, ty);
        let value = check(m, cx, written[k], parts.map(|p| p.0))?;
        ty = match parts {
            Some((_, var, cod)) => Some(ran(m.subst(cod, &[(var, value)]))?),
            None => None,
        };
        f = ran(m.app_value(f, value))?;
        k += 1;
    }
    Ok(f)
}

/// What stands at each binder of a head whose binders are known by name and plicity: the argument
/// that the text writes there, or nothing (an implicit that is left out). `columns` says how many
/// binders are filled; with none, as many as the explicit arguments reach. What is left over is
/// given back.
fn laid_out<'a>(
    binders: &[(String, Plicity)],
    columns: Option<usize>,
    args: &'a [(bool, Sx)],
) -> Read<(Vec<Option<&'a Sx>>, Vec<(bool, Sx)>)> {
    let mut explicit = args.iter().filter(|(b, _)| !b).map(|a| &a.1).peekable();
    let mut braced: Vec<&Sx> = args
        .iter()
        .filter(|(b, a)| *b && !is_a_level(*b, a))
        .map(|a| &a.1)
        .collect();
    let mut out = Vec::new();
    loop {
        let j = out.len();
        let implicit = binders.get(j).map(|b| b.1) == Some(Plicity::Implicit);
        let done = match columns {
            Some(c) => j == c,
            None => {
                j == binders.len()
                    || (explicit.peek().is_none() && (!implicit || braced.is_empty()))
            }
        };
        if done {
            break;
        }
        if !implicit {
            let arg = explicit
                .next()
                .ok_or("a call that does not write every explicit column")?;
            out.push(Some(arg));
            continue;
        }
        // by its name; or, if the first in braces has no name, that one
        let named = |a: &&Sx| matches!(a, Sx::NamedArg(n, _) if *n == binders[j].0);
        let at = braced.iter().position(named).or_else(|| {
            braced
                .first()
                .filter(|a| !matches!(a, Sx::NamedArg(..)))
                .map(|_| 0)
        });
        out.push(at.map(|k| match braced.remove(k) {
            Sx::NamedArg(_, t) => &**t,
            other => other,
        }));
    }
    Ok((out, explicit.map(|a| (false, a.clone())).collect()))
}

/// Values for the arguments of a head whose type and binders are known. **The one thing that the
/// reader works out for itself:** an argument that is not written (an implicit left out, a `_`) is
/// read off by first-order matching, from the expected type against the head's result type, or from
/// the type of a later argument against its binder's. It gives back the values with their types,
/// the result's type, and the arguments that are left over.
fn spine(
    m: &mut Model,
    cx: &mut Cx,
    head_ty: Val,
    binders: &[(String, Plicity)],
    columns: Option<usize>,
    args: &[(bool, Sx)],
    expected: Option<Val>,
) -> Read<(Vec<Typed<Val>>, Val, Vec<(bool, Sx)>)> {
    let (written, rest) = laid_out(binders, columns, args)?;
    // a hole for every binder; then what the expected type says of them
    let (mut holes, mut ty) = (Vec::new(), head_ty);
    for _ in &written {
        let (dom, var, cod) = binder_parts(m, Some(ty)).ok_or("applied to too much")?;
        let (h, h_value) = m.generic("?", dom);
        holes.push(h);
        ty = ran(m.subst(cod, &[(var, h_value)]))?;
    }
    let mut solved: Vec<(VarId, Val)> = Vec::new();
    if let (Some(expected), true) = (expected, rest.is_empty()) {
        read_off(m, ty, expected, &mut solved);
    }
    solved.retain(|(x, _)| holes.contains(x));
    // the written arguments, in order, each at its binder's type as far as that is decided
    for (j, arg) in written.iter().enumerate() {
        let Some(arg) = arg.filter(|a| !matches!(a, Sx::Blank)) else {
            continue;
        };
        let dom = ran(m.subst(m.vars[holes[j].0 as usize].ty, &solved))?;
        let open = m.mentions(dom, &holes);
        let value = check(m, cx, arg, (!open).then_some(dom))?;
        if open && let Some(actual) = ran(m.type_of_neutral(value))? {
            let mut found = Vec::new();
            read_off(m, dom, actual, &mut found);
            found.retain(|(x, _)| holes.contains(x) && !solved.iter().any(|(y, _)| x == y));
            solved.extend(found);
        }
        solved.retain(|(x, _)| *x != holes[j]);
        solved.push((holes[j], value));
    }
    if holes.iter().any(|h| !solved.iter().any(|(x, _)| x == h)) {
        return Err("an argument that is not written, and that nothing here decides".to_owned());
    }
    // a solution can stand over another hole: twice through is enough for what is read here
    let mut values = Vec::new();
    for h in &holes {
        let (value, ty) = (m.var_value(*h), m.vars[h.0 as usize].ty);
        let (value, ty) = (ran(m.subst(value, &solved))?, ran(m.subst(ty, &solved))?);
        values.push(Typed {
            value: ran(m.subst(value, &solved))?,
            ty: ran(m.subst(ty, &solved))?,
        });
    }
    let ty = ran(m.subst(ty, &solved))?;
    Ok((values, ran(m.subst(ty, &solved))?, rest))
}

/// Values along a declared telescope.
fn along(
    m: &mut Model,
    cx: &mut Cx,
    tele: &[VarId],
    base: &[(VarId, Val)],
    args: &[&Sx],
) -> Read<Vec<Val>> {
    let mut values = Vec::new();
    for arg in args {
        let ty = ran(m.entry_type(tele, base, &values))?;
        values.push(check(m, cx, arg, Some(ty))?);
    }
    Ok(values)
}

/// First-order matching of a declared target against an index's value: what an implicit field that
/// is not written must be, where the expected type says it outright.
fn read_off(m: &Model, declared: Val, value: Val, found: &mut Vec<(VarId, Val)>) {
    match (m.node(declared), m.node(value)) {
        (Node::Var(x), _) => found.push((*x, value)),
        (Node::Data(s, ps, is), Node::Data(t, qs, js)) if s == t => {
            ps.iter()
                .chain(is)
                .zip(qs.iter().chain(js))
                .for_each(|(x, y)| read_off(m, *x, *y, found));
        }
        (Node::Con(c, xs), Node::Con(d, ys)) if c == d => {
            xs.iter()
                .zip(ys)
                .for_each(|(x, y)| read_off(m, *x, *y, found));
        }
        (Node::Tuple(xs), Node::Tuple(ys)) => {
            xs.iter()
                .zip(ys)
                .for_each(|(x, y)| read_off(m, *x, *y, found));
        }
        _ => {}
    }
}

fn applied(
    m: &mut Model,
    cx: &mut Cx,
    head: &Sx,
    args: &[(bool, Sx)],
    expected: Option<Val>,
) -> Read<Val> {
    let Sx::Name(name) = head else {
        let f = check(m, cx, head, None)?;
        let ty = ran(m.type_of_neutral(f))?;
        return apply_to(m, cx, f, ty, args);
    };
    if let Some((_, value, ty)) = cx.locals.iter().rev().find(|l| l.0 == *name).cloned() {
        return apply_to(m, cx, value, ty, args);
    }
    let plain: Vec<&Sx> = args
        .iter()
        .filter(|(b, a)| !is_a_level(*b, a))
        .map(|a| &a.1)
        .collect();
    match name.as_str() {
        "𝕀" if plain.is_empty() => return Ok(m.interval()),
        "𝔽" if plain.is_empty() => return Ok(m.cofibrations()),
        "0" | "1" if plain.is_empty() => return Ok(m.end(name == "1")),
        "Id" if plain.len() == 3 => {
            let ty = check(m, cx, plain[0], None)?;
            let (a, b) = (
                check(m, cx, plain[1], Some(ty))?,
                check(m, cx, plain[2], Some(ty))?,
            );
            return Ok(m.data_value(prelude::ID, vec![ty, a], vec![b]));
        }
        "refl" if plain.is_empty() => return Ok(m.con_value(prelude::REFL, Vec::new())),
        "Prim.tr" if plain.len() >= 6 => {
            let ty = check(m, cx, plain[0], None)?;
            let a = check(m, cx, plain[1], Some(ty))?;
            let universe = m.universe_value(0);
            let family_ty = m.arrow(ty, universe);
            let family = check(m, cx, plain[2], Some(family_ty))?;
            let b = check(m, cx, plain[3], Some(ty))?;
            let e = check(m, cx, plain[4], None)?;
            let from = ran(m.app_value(family, b))?;
            let t = check(m, cx, plain[5], Some(from))?;
            let value = ran(m.tr_value(ty, a, family, b, e, t))?;
            let to = ran(m.app_value(family, a))?;
            let rest: Vec<(bool, Sx)> = plain[6..].iter().map(|a| (false, (*a).clone())).collect();
            return apply_to(m, cx, value, Some(to), &rest);
        }
        "Unit" if plain.is_empty() && !cx.names.sorts.contains_key("Unit") => {
            let level = args.iter().find(|(b, a)| is_a_level(*b, a));
            let level = level.and_then(|(_, a)| {
                if let Sx::Name(n) = a {
                    n.parse().ok()
                } else {
                    None
                }
            });
            return Ok(m.put(Node::Unit(level.unwrap_or(0))));
        }
        "J" | "J'" if plain.len() >= 6 => {
            let form = if name == "J" { JForm::J } else { JForm::JPrime };
            let ty = check(m, cx, plain[0], None)?;
            let a = check(m, cx, plain[1], Some(ty))?;
            // the motive's type: (b' : T) → Id T a b' → Type, or Id T b' a at J'
            let (end, end_value) = m.generic("b'", ty);
            let id = match form {
                JForm::J => m.data_value(prelude::ID, vec![ty, a], vec![end_value]),
                JForm::JPrime => m.data_value(prelude::ID, vec![ty, end_value], vec![a]),
            };
            let universe = m.universe_value(0);
            let over_q = m.arrow(id, universe);
            let motive_ty = m.pi_value(end, over_q);
            let motive = check(m, cx, plain[2], Some(motive_ty))?;
            let refl = m.con_value(prelude::REFL, Vec::new());
            let base_ty = ran(m.app_all(motive, &[a, refl]))?;
            let base = check(m, cx, plain[3], Some(base_ty))?;
            let b = check(m, cx, plain[4], Some(ty))?;
            let q = check(m, cx, plain[5], None)?;
            let value = m.j_value(form, ty, a, motive, base, b, q);
            let result_ty = ran(m.app_all(motive, &[b, q]))?;
            let rest: Vec<(bool, Sx)> = plain[6..].iter().map(|a| (false, (*a).clone())).collect();
            return apply_to(m, cx, value, Some(result_ty), &rest);
        }
        _ => {}
    }
    if let Some(&sort) = cx.names.sorts.get(name) {
        let (params, indices) = {
            let d = &m.data[sort.0 as usize];
            (d.params.clone(), d.indices.clone())
        };
        if plain.len() != params.len() + indices.len() {
            return Err(format!(
                "`{name}` is not applied to all its parameters and indices"
            ));
        }
        let ps = along(m, cx, &params, &[], &plain[..params.len()])?;
        let base = m.params_of_data(sort, &ps);
        let is = along(m, cx, &indices, &base, &plain[params.len()..])?;
        return Ok(m.data_value(sort, ps, is));
    }
    if let Some(candidates) = cx.names.cons.get(name) {
        return constructor(m, cx, name, candidates, args, expected);
    }
    if let Some(global) = cx.names.globals.get(name).cloned() {
        let (values, ty, rest) = spine(m, cx, global.ty, &global.binders, None, args, expected)?;
        let values: Vec<Val> = values.iter().map(|v| v.value).collect();
        let f = app_along(m, global.value, global.ty, &values)?;
        return apply_to(m, cx, f, Some(ty), &rest);
    }
    if let Some((sort, derived)) = name.rsplit_once('.')
        && let Some(&s) = cx.names.sorts.get(sort)
    {
        // `{κ}`, where it is written
        let level = args
            .iter()
            .find(|(b, a)| is_a_level(*b, a))
            .and_then(|(_, a)| {
                if let Sx::Name(n) = a {
                    n.parse().ok()
                } else {
                    None
                }
            })
            .unwrap_or(0);
        let prim = match derived {
            "no_confusion" => Prim::NoConfusion(level),
            "Below" => Prim::Below(level),
            "rec_below" => Prim::RecBelow(level),
            "below" => Prim::BelowValue(level),
            _ => {
                let con = derived
                    .strip_prefix("ap_")
                    .and_then(|c| cx.names.cons.get(c));
                let con = con.and_then(|cs| cs.iter().find(|c| m.cons[c.0 as usize].sort == s));
                Prim::Ap(*con.ok_or_else(|| format!("no derived definition `{name}`"))?)
            }
        };
        let f = ran(m.prim_value(prim, s, Vec::new()))?;
        return apply_to(m, cx, f, None, args);
    }
    Err(format!("`{name}` is not in scope"))
}

/// A constructor applied. Its name is resolved by the expected type, where there is one. An implicit
/// field that is not written is read off the expected type's indices, if it stands there outright.
fn constructor(
    m: &mut Model,
    cx: &mut Cx,
    name: &str,
    candidates: &[ConId],
    args: &[(bool, Sx)],
    expected: Option<Val>,
) -> Read<Val> {
    let at = expected.map(|ty| m.node(ty).clone());
    let (con, ps, indices) = match at {
        Some(Node::Data(s, ps, is)) => {
            let con = candidates.iter().find(|c| m.cons[c.0 as usize].sort == s);
            (
                *con.ok_or_else(|| format!("`{name}` is no constructor of the expected type"))?,
                ps,
                is,
            )
        }
        _ if candidates.len() == 1 => (candidates[0], Vec::new(), Vec::new()),
        _ => return Err(format!("`{name}` is overloaded, and no type is expected")),
    };
    let (sort, tele, implicit, target, dims) = {
        let info = &m.cons[con.0 as usize];
        (
            info.sort,
            info.fields.clone(),
            info.implicit.clone(),
            info.target.clone(),
            info.dims.clone(),
        )
    };
    let mut read = Vec::new();
    target
        .iter()
        .zip(&indices)
        .for_each(|(t, i)| read_off(m, *t, *i, &mut read));
    let base = m.params_of_data(sort, &ps);
    let mut binders: Vec<(String, Plicity)> = tele
        .iter()
        .zip(&implicit)
        .map(|(z, i)| {
            let plicity = if *i {
                Plicity::Implicit
            } else {
                Plicity::Explicit
            };
            (m.vars[z.0 as usize].name.clone(), plicity)
        })
        .collect();
    binders.extend(
        dims.iter()
            .map(|i| (m.vars[i.0 as usize].name.clone(), Plicity::Explicit)),
    );
    let (mut written, rest) = laid_out(&binders, Some(binders.len()), args)
        .map_err(|_| format!("`{name}` is not applied to all its fields"))?;
    let at = written.split_off(tele.len());
    if !rest.is_empty() {
        return Err(format!("`{name}` is applied to too much"));
    }
    let mut fields = Vec::new();
    for (z, written) in tele.iter().zip(written) {
        let ty = if ps.is_empty() && !m.data[sort.0 as usize].params.is_empty() {
            None
        } else {
            Some(ran(m.entry_type(&tele, &base, &fields))?)
        };
        fields.push(match written {
            Some(arg) if !matches!(arg, Sx::Blank) => check(m, cx, arg, ty)?,
            _ => read
                .iter()
                .find(|(x, _)| x == z)
                .map(|(_, v)| *v)
                .ok_or_else(|| format!("a field of `{name}` that is not written"))?,
        });
    }
    let interval = m.interval();
    for r in at {
        let r = r.ok_or_else(|| format!("a dimension of `{name}` that is not written"))?;
        fields.push(check(m, cx, r, Some(interval))?);
    }
    Ok(m.con_value(con, fields))
}

/// `elim e as P [ c x (y → h) ↦ t | … ]`: the kernel's eliminator (12.1), a flat case for each
/// constructor.
fn eliminator(
    m: &mut Model,
    cx: &mut Cx,
    scrutinee: &Sx,
    motive: &Sx,
    cases: &[(Sx, Sx)],
) -> Read<Val> {
    let x = check(m, cx, scrutinee, None)?;
    let ty = ran(m.type_of_neutral(x))?.map(|ty| m.node(ty).clone());
    let Some(Node::Data(sort, ps, indices)) = ty else {
        return Err("the scrutinee of an `elim … as` is a neutral at a data type".to_owned());
    };
    // the motive's type: (ȳ : I) → X ps ȳ → Type
    let base = m.params_of_data(sort, &ps);
    let tele = m.data[sort.0 as usize].indices.clone();
    let (mut vars, mut ys) = (Vec::new(), Vec::new());
    for _ in 0..tele.len() {
        let ty = ran(m.entry_type(&tele, &base, &ys))?;
        let (y, y_value) = m.generic("y", ty);
        vars.push(y);
        ys.push(y_value);
    }
    let at = m.data_value(sort, ps.clone(), ys);
    vars.push(m.generic("x'", at).0);
    let universe = m.universe_value(0);
    let motive_ty = vars
        .into_iter()
        .rev()
        .fold(universe, |cod, y| m.pi_value(y, cod));
    let motive = check(m, cx, motive, Some(motive_ty))?;
    let mut node = ElimNode {
        sort,
        ps,
        motive,
        siblings: Vec::new(),
        level: 0,
        methods: Vec::new(),
        indices,
        scrutinee: x,
    };
    for con in m.data[sort.0 as usize].cons.clone() {
        let (name, fields, implicit) = {
            let info = &m.cons[con.0 as usize];
            (
