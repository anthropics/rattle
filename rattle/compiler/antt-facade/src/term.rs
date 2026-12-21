// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The terms that a host can generate.

use std::hash::Hash;
use std::hash::Hasher;
use std::mem;

use crate::levels::Level;
use crate::levels::Levels;
use crate::project::Path;

/// A term of the surface language, so antt infers its implicit arguments.
///
/// Cloning and comparing recurse, so they are only for a node without its children.
#[derive(Clone, Default, PartialEq, Eq)]
pub enum Term {
    /// An item that a module exports, which may be this one.
    Global(Path, String),
    /// The same, at these further levels.
    GlobalAt(Path, String, Levels),
    /// A bound variable. The outermost binder is number 0, in a definition's type and again in its body.
    /// A binder named `_` counts too, though no snippet can name it.
    Local(usize),
    /// The same, where the innermost binder is number 0.
    Innermost(usize),
    /// The innermost variable of this name.
    Variable(String),
    Number(u128),
    Apply(Box<Term>, Box<Term>),
    Lambda(String, Box<Term>),
    Pi(String, Box<Term>, Box<Term>),
    Let(String, Box<Term>, Box<Term>),
    /// `let instance _ = value in body`, which binds a variable.
    LetInstance(Box<Term>, Box<Term>),
    /// No field is in scope in another's type.
    RecordType(Fields),
    /// A record type whose fields are binders for the later fields' types.
    Telescope(Fields),
    Record(Fields),
    Project(Box<Term>, String),
    Pair(Box<Term>, Box<Term>),
    /// The first, unless it is or applies a global that another module doesn't export.
    OrElse(Box<Term>, Box<Term>),
    Snippet(Snippet),
    /// A call of one of antt's tactics, with its list.
    Tactic(String, Fields),
    /// A function by cases. Each field is a constructor of this module, and its λs bind the
    /// constructor's arguments. A definition that is one, under its λs, may call itself on those.
    Cases(Path, Fields),
    /// `Type n`
    Universe(u32),
    /// `Type (𝓁 + n)`, in a module that takes a level.
    UniverseAboveLevel(u32),
    UniverseAt(Level),
    /// A number that tells levels apart. The logic's is 0, `n` is `n + 1`, and a further level `m` has
    /// the variable `m-number`, which a definition takes implicitly if it needs it.
    LevelNumber(Level),
    /// `Type _`, where a body or a later argument decides it.
    UniverseOfBody,
    /// `Type κ`, in a definition whose sort is the next form, or whose body ends in this one.
    OwnUniverse,
    /// `Type ((κ ⊔ 𝓁) + 1)`, which gives a declared record a level parameter `κ` of its own.
    UniverseAboveBothLevels,
    /// `⦃name : domain⦄ → codomain`. With an empty name it binds no variable. Only that kind may
    /// come before a declaration's parameters.
    InstancePi(String, Box<Term>, Box<Term>),
    /// The type of a declared record's field `f`, such that `r.x` also finds `r.f.x`.
    Opened(Box<Term>),

    // These two may only be a definition's whole body, after its λs.
    /// A data type, whose parameters are those λs. Each field is a constructor and its type.
    Data(Fields),
    /// A declared record, likewise. Its fields are binders for the later fields' types.
    Declared(Fields),

    /// A child that [`Preorder::finish`] replaces. A check refuses any that is left.
    #[default]
    Missing,
}

impl Term {
    pub fn own_universe() -> Term {
        Term::OwnUniverse
    }

    pub fn universe_above_both_levels() -> Term {
        Term::UniverseAboveBothLevels
    }

    pub fn universe_of_body() -> Term {
        Term::UniverseOfBody
    }

    pub fn global(module: Path, item: &str) -> Term {
        Term::Global(module, item.to_string())
    }

    pub fn global_at(module: Path, item: &str, levels: Levels) -> Term {
        Term::GlobalAt(module, item.to_string(), levels)
    }

    /// A term that an author wrote, starting at `column`.
    pub fn snippet(text: &str, column: usize, location_id: u32, level: &str) -> Term {
        Term::Snippet(Snippet {
            text: text.to_string(),
            column: column.try_into().expect("a column fits in 32 bits"),
            location_id,
            level: level.to_string(),
        })
    }

    pub fn number(high: u64, low: u64) -> Term {
        Term::Number(u128::from(high) << 64 | u128::from(low))
    }

    pub fn variable(name: &str) -> Term {
        Term::Variable(name.to_string())
    }

    pub fn apply(function: Term, argument: Term) -> Term {
        Term::Apply(function.into(), argument.into())
    }

    pub fn lambda(name: &str, body: Term) -> Term {
        Term::Lambda(name.to_string(), body.into())
    }

    pub fn pi(name: &str, domain: Term, codomain: Term) -> Term {
        Term::Pi(name.to_string(), domain.into(), codomain.into())
    }

    pub fn let_in(name: &str, value: Term, body: Term) -> Term {
        Term::Let(name.to_string(), value.into(), body.into())
    }

    pub fn let_instance(value: Term, body: Term) -> Term {
        Term::LetInstance(value.into(), body.into())
    }

    pub fn project(record: Term, field: &str) -> Term {
        Term::Project(record.into(), field.to_string())
    }

    pub fn or_else(first: Term, second: Term) -> Term {
        Term::OrElse(first.into(), second.into())
    }

    pub fn pair(first: Term, second: Term) -> Term {
        Term::Pair(first.into(), second.into())
    }

    pub fn instance_pi(name: &str, domain: Term, codomain: Term) -> Term {
        Term::InstancePi(name.to_string(), domain.into(), codomain.into())
    }

    pub fn tactic(name: &str, fields: Fields) -> Term {
        Term::Tactic(name.to_string(), fields)
    }

    pub fn cases(module: Path, fields: Fields) -> Term {
        Term::Cases(module, fields)
    }

    pub fn opened(ty: Term) -> Term {
        Term::Opened(ty.into())
    }

    pub(crate) fn child_count(&self) -> usize {
        match self {
            Term::Global(..)
            | Term::GlobalAt(..)
            | Term::UniverseAt(_)
            | Term::LevelNumber(_)
            | Term::Local(_)
            | Term::Innermost(_)
            | Term::Variable(_)
            | Term::Number(_)
            | Term::Snippet(_)
            | Term::Universe(_)
            | Term::UniverseAboveLevel(_)
            | Term::UniverseOfBody
            | Term::OwnUniverse
            | Term::UniverseAboveBothLevels
            | Term::Missing => 0,
            Term::Lambda(..) | Term::Project(..) | Term::Opened(_) => 1,
