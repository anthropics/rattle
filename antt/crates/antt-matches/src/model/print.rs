











                        extra.push(format!("z·{}·{made}", info.name));
                        fields.push(extra[extra.len() - 1].clone());
                        format!("{} ↦ {}", self.antt_face(*face), self.antt(value))
                        format!("{} ↦ {}", self.antt_face(*face), self.antt(value))
                        made += 1;
                    "(({} : {}) → {})",
                    "(({} : 𝕀) → {} [ {} ])",
                    "(elim {} as {} [ {} ])",
                    .collect();
                    .collect();
                    .collect();
                    .collect();
                    .cons
                    .iter()
                    .iter()
                    .map(|(c, m)| self.antt_case(*sort, *c, m))
                    .map(|(face, value)| {
                    .map(|(face, value)| {
                    .map(|(x, ty)| format!("({} : {})", self.antt_name(*x), self.antt(ty)))
                    .zip(methods)
                    body = inner;
                    cases.join(" | ")
                    f.clone()
                    fields.extend(dims.iter().map(|i| self.antt_name(*i)));
                    fields[last] = self.antt(&raw[last].1);
                    for _ in &info.dims {
                    format!("{{{} = {f}}}", self.vars[info.fields[k].0 as usize].name)
                    Prim::Ap(c) => format!("{sort}.ap_{}", self.cons[c.0 as usize].name),
                    Prim::Below(l) => format!("{sort}.Below {{{l}}}"),
                    Prim::BelowValue(l) => format!("{sort}.below {{{l}}}"),
                    Prim::NoConfusion(l) => format!("{sort}.no_confusion {{{l}}}"),
                    Prim::RecBelow(l) => format!("{sort}.rec_below {{{l}}}"),
                    rows.join(" | ")
                    self.antt(cod)
                    self.antt(dom),
                    self.antt(family),
                    self.antt(motive),
                    self.antt(scrutinee),
                    self.antt_name(*x),
                    self.antt_names(dims),
                    }
                    })
                    })
                (of, _) => format!("({of}).{k}"),
                (of, _) if of.starts_with('(') => format!("{of}.{k}"),
                (of, Term::Var(_)) => format!("{of}.{k}"),
                )
                )
                )
                *body = inner;
                ..
                .chars()
                .collect();
                .map(|d| char::from_u32('₀' as u32 + d.to_digit(10).unwrap_or(0)).unwrap_or('₀'))
                // the last field has no binder
                _ => {
                extra.push(format!("z·{}·{made}", info.name));
                extra[extra.len() - 1].clone()
                field
                format!(
                format!(
                format!(
                format!("({field} → {})", binder(&mut body))
                format!("({} [ {} ])", self.antt(ty), rows.join(" | "))
                format!("({})", fields.join(" , "))
                format!("({})", fields.join(" × "))
                format!("(λ {}. {})", self.antt_names(dims), self.antt(body))
                format!("?{}", self.show_term(t).replace(' ', "·"))
                if info.implicit.get(k) == Some(&true) {
                if let Term::Sigma(raw) = t {
                let (x, inner): (&VarId, &Rc<Term>) = (x, inner);
                let cases: Vec<String> = self.data[sort.0 as usize]
                let fields: Vec<String> = fields
                let fields: Vec<String> = fields.iter().map(|f| self.antt(f)).collect();
                let fields: Vec<String> = fields.iter().map(|f| self.antt(f)).collect();
                let last = fields.len() - 1;
                let mut fields = fields;
                let rows: Vec<String> = (faces.iter())
                let rows: Vec<String> = (faces.iter())
                let sort = &self.data[s.0 as usize].name;
                made += 1;
                match prim {
                methods,
                motive,
                scrutinee,
                self.antt_con(*c, &fields)
                self.antt_name(*x)
                sort,
                Term::ExtLam(dims, inner) if extra.is_empty() && dims.len() == info.dims.len() => {
                }
                }
                }
                }
                }
                } else {
            .collect();
            .enumerate()
            .iter()
            .map(|(k, f)| {
            .to_owned();
            .trim_end_matches(')')
            .trim_start_matches('(')
            // (a proof is never written)
            // (the surface text writes neither)
            _ => {
            fields.push(if self.ends_in(self.vars[z.0 as usize].ty, sort) {
            format!("{pattern} ↦ ({body} {})", extra.join(" "))
            format!("{pattern} ↦ {body}")
            let field = binder(&mut body);
            match body {
            pattern
            pattern + ")"
            return head;
            return info.name.clone();
            return info.name.clone();
            Term::App(f, args) => self.antt_applied(self.antt(f), args),
            Term::Ascribe(ty, t) => format!("(the {} {})", self.antt(ty), self.antt(t)),
            Term::Cof(face) => format!("({})", self.antt_face(*face)),
            Term::Cofibrations => "𝔽".to_owned(),
            Term::Con(c, _) if *c == prelude::REFL => "refl".to_owned(),
            Term::Con(c, fields) => {
            Term::Data(s, args) => self.antt_applied(self.data[s.0 as usize].name.clone(), args),
            Term::Derived(s, prim) => {
            Term::Dim(end) => u8::from(*end).to_string(),
            Term::Elim {
            Term::Ext(dims, family, faces) => {
            Term::ExtApp(e, dims) => self.antt_applied(self.antt(e), dims),
            Term::ExtLam(dims, body) => {
            Term::InS(t) | Term::OutS(t) => self.antt(t),
            Term::Interval => "𝕀".to_owned(),
            Term::J(JForm::J, parts) => self.antt_applied("J".to_owned(), parts),
            Term::J(JForm::JPrime, parts) => self.antt_applied("J'".to_owned(), parts),
            Term::Lam(x, body) => format!("(λ {}. {})", self.antt_name(*x), self.antt(body)),
            Term::Lam(x, inner) if extra.is_empty() => {
            Term::Named(name) => name.to_string(),
            Term::Pi(x, dom, cod) => {
            Term::Proj(p, k) => match (self.antt(p), &**p) {
            Term::Proof | Term::Pretype | Term::Meta(_) | Term::Body(_) => {
            Term::Proofs(face) => format!("[ {} ]", self.antt_face(*face)),
            Term::Record(r, ps) => self.antt_applied(self.records[r.0 as usize].name.clone(), ps),
            Term::Refl => "refl".to_owned(),
            Term::Sigma(fields) => {
            Term::Sub(ty, faces) => {
            Term::Tuple(fields) => {
            Term::Tuple(fields) if fields.is_empty() => "record {}".to_owned(),
            Term::Unit(l) => format!("(Unit {{{l}}})"),
            Term::Universe(l) => format!("(Type {l})"),
            Term::Var(x) => self.antt_name(*x),
            x.0.to_string()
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
            } => {
            } else {
            })
            });
            },
        // (the brackets of a last `(t → h)` went with the pattern's own)
        // a path constructor's dimensions are the pattern's last names: the method is a `⟨ī⟩ t` under its fields
        for z in &info.fields {
        format!("({head} {})", args.join(" "))
        format!("({} {})", info.name, fields.join(" "))
        format!("{stem}{digits}")
        if !info.dims.is_empty() {
        if args.is_empty() {
        if extra.is_empty() {
        if fields.is_empty() {
        if info.zone == Zone::Outer {
        let (mut body, mut extra, mut made) = (method, Vec::new(), 0);
        let args: Vec<String> = args.iter().map(|a| self.antt(a)).collect();
        let body = self.antt(body);
        let digits: String =
        let fields: Vec<String> = fields
        let info = &self.cons[c.0 as usize];
        let info = &self.cons[c.0 as usize];
        let info = &self.vars[x.0 as usize];
        let mut binder = |body: &mut &Term| match *body {
        let mut fields = Vec::new();
        let names: Vec<String> = xs.iter().map(|x| self.antt_name(*x)).collect();
        let pattern = if fields.last().is_some_and(|f| f.ends_with(')')) {
        let pattern = pattern
        let pattern = self.antt_con(c, &fields);
        let stem = if info.name == "_" { "x" } else { &info.name };
        match t {
        names.join(" ")
        self.antt(&self.read_back(v))
        self.show_face_by(face, &|x| self.antt_name(x))
        }
        }
        }
        }
        }
        }
        }
        } else {
        } else {
        };
        };
    /// A case of an `elim … as`: the method's λs become the pattern's binders, each recursive field
    /// A constructor applied: an implicit field by its name.
    /// A term as surface text.
    /// A value as surface text.
    /// applied to names made here.
    /// with its hypothesis. A method that is no λ over all that it takes (9.3 says that it is) is
    fn antt_applied(&self, head: String, args: &[Rc<Term>]) -> String {
    fn antt_case(&self, sort: SortId, c: ConId, method: &Term) -> String {
    fn antt_con(&self, c: ConId, fields: &[String]) -> String {
    fn antt_face(&self, face: Face) -> String {
    fn antt_name(&self, x: VarId) -> String {
    fn antt_names(&self, xs: &[VarId]) -> String {
    pub fn antt(&self, t: &Term) -> String {
    pub fn antt_value(&self, v: Val) -> String {
    }
    }
    }
    }
    }
    }
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! A printer of the model's terms as antt's own surface text, so that antt's kernel can judge what
//! braces. Everything is bracketed. **A binder's name is made unique** by its number, written in
//! is `elim x as P [ c a (t → h) ↦ … | … ]`, with a case for each constructor, whose binders are the
//! method's own λs; J, J' and the derived definitions by their names, a derived definition's κ in
//! subscript digits: the model's names repeat, and the surface has no way to tell two apart. A
//! The form is that of the specification's run texts (`spec/texts/TR1-tail/Lib.antt`): an eliminator
//! this crate emits before the real implementation of `Sem` exists.
//! variable of Γ keeps its name.
/// `the A t` (8.1) has no surface form. A text that has one among its terms begins with this line.
impl Model {
pub const THE: &str = "abbrev the {ℓ} : (A : Type ℓ) → A → A\nthe A x = x\n";
use std::rc::Rc;
use super::{ConId, Face, JForm, Model, Prim, SortId, Term, Val, VarId, Zone, prelude};
}
