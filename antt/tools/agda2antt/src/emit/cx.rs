// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The translation context: antt names for de Bruijn indices, what sort of thing each local
//! is, and fresh-name generation against everything in scope.

use crate::names::{RESERVED, sanitize, sanitize_binder};
use crate::syntax::{QName, Term};
use std::collections::HashSet;
use std::rc::Rc;

#[derive(Clone, Debug)]
pub enum LocalKind {
    /// an ordinary term variable, with its Agda type when known (clause telescopes and Π
    /// binders know it; a λ binder only when the λ is checked against a Π, term.rs eta_arg)
    Term(Option<Rc<Term>>),
    /// a dimension variable (Agda type I)
    Dim,
    /// a level parameter
    Level,
    /// an IsOne proof: never written; a use is an error of the translation
    Proof,
    /// inside a record declaration: the record value whose projections are the earlier fields
    RecordSelf(QName),
    /// inside a copattern definition's where block: projections are the where-bound 'prefix-f'
    RecordSelfAs(QName, String),
}

#[derive(Clone, Debug)]
pub struct Local {
    pub name: String,
    pub kind: LocalKind,
}

#[derive(Clone, Debug, Default)]
pub struct Cx {
    pub locals: Vec<Local>,
    /// names that must not be captured by a binder: the module's own definitions, the support
    /// modules' names and the data constructors in scope (emit_module builds the set), plus
    /// anything a caller reserves
    pub taboo: HashSet<String>,
    /// names in scope in the output that are no Agda binders, so not in 'locals': binders the
    /// emitter writes itself around translated text (an 'elim' over fresh names, a 'let' for a
    /// pattern λ's subject, the binder 'r' of a record pattern, a named hypothesis 'yᴰ'), and a
    /// record's field names inside its declaration (decl.rs record_decl). Fresh names avoid them, an
    /// imported name spelled alike is qualified, and an own name spelled alike is a hole (refer_in).
    /// unlift::Hyp::name, which is printed nowhere, is treated alike
    pub reserved: HashSet<String>,
}

impl Cx {
    pub fn new(taboo: HashSet<String>) -> Cx {
        Cx {
            locals: Vec::new(),
            taboo,
            reserved: HashSet::new(),
        }
    }

    pub fn lookup(&self, index: usize) -> Option<&Local> {
        self.locals
            .len()
            .checked_sub(1 + index)
            .map(|i| &self.locals[i])
    }

    /// A name for a new binder, from Agda's suggestion, distinct from everything in scope.
    pub fn fresh(&self, suggestion: &str) -> String {
        self.fresh_but(suggestion, |_| false)
    }

    /// 'fresh', also distinct from every name 'also_taken' holds: for a binder that is written
    /// around text translated before the binder existed, where the names that text mentions
    /// are taken too although no context says so.
