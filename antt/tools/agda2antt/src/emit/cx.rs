













                .find(|s| !s.is_empty())
                .rsplit('.')
                .unwrap_or(suggestion);
                ['₀', '₁', '₂', '₃', '₄', '₅', '₆', '₇', '₈', '₉'][d.to_digit(10).unwrap() as usize]
                || also_taken(n)
                || RESERVED.contains(&n)
                || self.locals.iter().any(|l| l.name == n)
                || self.reserved.contains(n)
            "x".to_string()
            .chars()
            .checked_sub(1 + index)
            .collect();
            .len()
            .map(|d| {
            .map(|i| &self.locals[i])
            .to_string()
            // generated names like "y.A": keep the informative last segment
            let last = suggestion
            locals: Vec::new(),
            name.push('\'');
            reserved: HashSet::new(),
            sanitize_binder(last)
            self.taboo.contains(n)
            taboo,
            })
        "ℓ".to_string()
        Cx {
        k += 1;
        let base = if suggestion == "_" || suggestion.is_empty() {
        let in_scope = |n: &str| {
        let len = self.locals.len();
        let mut name = base.clone();
        let name = self.fresh(suggestion);
        let name = self.fresh(suggestion);
        let sub: String = k
        name
        name
        name
        name = format!("{base}{sub}");
        sanitize(suggestion)
        self.fresh_but(suggestion, |_| false)
        self.locals
        self.locals.push(Local { name, kind });
        self.locals.truncate(len - n);
        self.push(name.clone(), kind);
        self.reserved.insert(name.clone());
        while in_scope(&name) {
        }
        }
        } else {
        };
        };
    /// 'fresh', also distinct from every name 'also_taken' holds: for a binder that is written
    /// a dimension variable (Agda type I)
    /// A fresh name for a binder the emitter writes itself (see 'reserved'): in scope in the
    /// a level parameter
    /// A name for a new binder, from Agda's suggestion, distinct from everything in scope.
    /// an IsOne proof: never written; a use is an error of the translation
    /// an ordinary term variable, with its Agda type when known (clause telescopes and Π
    /// anything a caller reserves
    /// are taken too although no context says so.
    /// around text translated before the binder existed, where the names that text mentions
    /// Bind with a fresh name derived from the suggestion; returns the name.
    /// binders know it; a λ binder only when the λ is checked against a Π, term.rs eta_arg)
    /// emitter writes itself around translated text (an 'elim' over fresh names, a 'let' for a
    /// imported name spelled alike is qualified, and an own name spelled alike is a hole (refer_in).
    /// inside a copattern definition's where block: projections are the where-bound 'prefix-f'
    /// inside a record declaration: the record value whose projections are the earlier fields
    /// modules' names and the data constructors in scope (emit_module builds the set), plus
    /// names in scope in the output that are no Agda binders, so not in 'locals': binders the
    /// names that must not be captured by a binder: the module's own definitions, the support
    /// output from here on, invisible to de Bruijn lookups.
    /// pattern λ's subject, the binder 'r' of a record pattern, a named hypothesis 'yᴰ'), and a
    /// record's field names inside its declaration (decl.rs record_decl). Fresh names avoid them, an
    /// unlift::Hyp::name, which is printed nowhere, is treated alike
    Dim,
    let base = if plain {
    let mut k = 0;
    let mut name = base.clone();
    let plain = !suggestion.contains('.') && suggestion != "_" && !suggestion.is_empty();
    Level,
    name
    Proof,
    pub fn bind(&mut self, suggestion: &str, kind: LocalKind) -> String {
    pub fn fresh(&self, suggestion: &str) -> String {
    pub fn fresh_but(&self, suggestion: &str, also_taken: impl Fn(&str) -> bool) -> String {
    pub fn lookup(&self, index: usize) -> Option<&Local> {
    pub fn new(taboo: HashSet<String>) -> Cx {
    pub fn pop(&mut self, n: usize) {
    pub fn push(&mut self, name: String, kind: LocalKind) {
    pub fn reserve(&mut self, suggestion: &str) -> String {
    pub kind: LocalKind,
    pub locals: Vec<Local>,
    pub name: String,
    pub reserved: HashSet<String>,
    pub taboo: HashSet<String>,
    RecordSelf(QName),
    RecordSelfAs(QName, String),
    Term(Option<Rc<Term>>),
    while taken.contains(&name) || RESERVED.contains(&name.as_str()) {
    }
    }
    }
    }
    }
    }
    }
    }
    }
    } else {
    };
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug, Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! is, and fresh-name generation against everything in scope.
//! The translation context: antt names for de Bruijn indices, what sort of thing each local
/// A fresh level-parameter name: Agda's if it is a plain identifier, else ℓ, ℓ₁, …
impl Cx {
pub enum LocalKind {
pub fn level_name(suggestion: &str, taken: &[String]) -> String {
pub struct Cx {
pub struct Local {
use crate::names::{RESERVED, sanitize, sanitize_binder};
use crate::syntax::{QName, Term};
use std::collections::HashSet;
use std::rc::Rc;
}
}
}
}
}
