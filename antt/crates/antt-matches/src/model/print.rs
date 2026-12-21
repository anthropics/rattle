// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A printer of the model's terms as antt's own surface text, so that antt's kernel can judge what
//! this crate emits before the real implementation of `Sem` exists.
//!
//! The form is that of the specification's run texts (`spec/texts/TR1-tail/Lib.antt`): an eliminator
//! is `elim x as P [ c a (t → h) ↦ … | … ]`, with a case for each constructor, whose binders are the
//! method's own λs; J, J' and the derived definitions by their names, a derived definition's κ in
//! braces. Everything is bracketed. **A binder's name is made unique** by its number, written in
//! subscript digits: the model's names repeat, and the surface has no way to tell two apart. A
//! variable of Γ keeps its name.

use std::rc::Rc;

use super::{ConId, Face, JForm, Model, Prim, SortId, Term, Val, VarId, Zone, prelude};

/// `the A t` (8.1) has no surface form. A text that has one among its terms begins with this line.
pub const THE: &str = "abbrev the {ℓ} : (A : Type ℓ) → A → A\nthe A x = x\n";

impl Model {
    fn antt_name(&self, x: VarId) -> String {
        let info = &self.vars[x.0 as usize];
        if info.zone == Zone::Outer {
            return info.name.clone();
        }
        let stem = if info.name == "_" { "x" } else { &info.name };
        let digits: String =
            x.0.to_string()
                .chars()
                .map(|d| char::from_u32('₀' as u32 + d.to_digit(10).unwrap_or(0)).unwrap_or('₀'))
                .collect();
        format!("{stem}{digits}")
    }

    fn antt_applied(&self, head: String, args: &[Rc<Term>]) -> String {
        if args.is_empty() {
            return head;
        }
        let args: Vec<String> = args.iter().map(|a| self.antt(a)).collect();
        format!("({head} {})", args.join(" "))
    }

    /// A constructor applied: an implicit field by its name.
    fn antt_con(&self, c: ConId, fields: &[String]) -> String {
        let info = &self.cons[c.0 as usize];
        if fields.is_empty() {
            return info.name.clone();
        }
        let fields: Vec<String> = fields
            .iter()
            .enumerate()
            .map(|(k, f)| {
                if info.implicit.get(k) == Some(&true) {
                    format!("{{{} = {f}}}", self.vars[info.fields[k].0 as usize].name)
                } else {
                    f.clone()
                }
            })
            .collect();
        format!("({} {})", info.name, fields.join(" "))
    }

    /// A case of an `elim … as`: the method's λs become the pattern's binders, each recursive field
    /// with its hypothesis. A method that is no λ over all that it takes (9.3 says that it is) is
    /// applied to names made here.
    fn antt_case(&self, sort: SortId, c: ConId, method: &Term) -> String {
        let info = &self.cons[c.0 as usize];
        let (mut body, mut extra, mut made) = (method, Vec::new(), 0);
        let mut binder = |body: &mut &Term| match *body {
            Term::Lam(x, inner) if extra.is_empty() => {
                let (x, inner): (&VarId, &Rc<Term>) = (x, inner);
                *body = inner;
                self.antt_name(*x)
            }
            _ => {
                made += 1;
                extra.push(format!("z·{}·{made}", info.name));
                extra[extra.len() - 1].clone()
            }
        };
        let mut fields = Vec::new();
        for z in &info.fields {
            let field = binder(&mut body);
            fields.push(if self.ends_in(self.vars[z.0 as usize].ty, sort) {
                format!("({field} → {})", binder(&mut body))
            } else {
                field
            });
        }
        // a path constructor's dimensions are the pattern's last names: the method is a `⟨ī⟩ t` under its fields
        if !info.dims.is_empty() {
            match body {
                Term::ExtLam(dims, inner) if extra.is_empty() && dims.len() == info.dims.len() => {
                    fields.extend(dims.iter().map(|i| self.antt_name(*i)));
                    body = inner;
                }
                _ => {
                    for _ in &info.dims {
                        made += 1;
                        extra.push(format!("z·{}·{made}", info.name));
                        fields.push(extra[extra.len() - 1].clone());
                    }
                }
            }
        }
        let pattern = self.antt_con(c, &fields);
        let pattern = pattern
            .trim_start_matches('(')
            .trim_end_matches(')')
            .to_owned();
        // (the brackets of a last `(t → h)` went with the pattern's own)
        let pattern = if fields.last().is_some_and(|f| f.ends_with(')')) {
            pattern + ")"
        } else {
            pattern
        };
        let body = self.antt(body);
        if extra.is_empty() {
            format!("{pattern} ↦ {body}")
        } else {
            format!("{pattern} ↦ ({body} {})", extra.join(" "))
        }
    }

    fn antt_face(&self, face: Face) -> String {
        self.show_face_by(face, &|x| self.antt_name(x))
    }

    fn antt_names(&self, xs: &[VarId]) -> String {
