







































                    fields.len().hash(state);
                    let fields = fields.iter().rev();
                    pending.extend([(None, Some(&**second)), (None, Some(&**first))])
                    pending.extend([(Some(field), None), (None, Some(&**record))])
                    pending.extend(fields.map(|(name, term)| (Some(name), Some(term))));
                ([Some(only), None], None)
                *child = later.pop().unwrap_or_default();
                module.hash(state);
                name.hash(state);
                Term::Apply(first, second)
                Term::Global(module, item) => (module, item).hash(state),
                Term::GlobalAt(module, item, levels) => (module, item, levels).hash(state),
                Term::Lambda(_, only) | Term::Opened(only) => pending.push((None, Some(only))),
                Term::Local(number) | Term::Innermost(number) => number.hash(state),
                Term::Number(number) => number.hash(state),
                Term::Project(record, field) => {
                Term::RecordType(Fields(fields))
                Term::Snippet(snippet) => snippet.hash(state),
                Term::Universe(level) | Term::UniverseAboveLevel(level) => level.hash(state),
                Term::UniverseAt(level) | Term::LevelNumber(level) => level.hash(state),
                Term::UniverseOfBody
                Term::Variable(name) => name.hash(state),
                | Term::Cases(_, Fields(fields))
                | Term::Data(Fields(fields))
                | Term::Declared(Fields(fields)) => {
                | Term::InstancePi(_, first, second)
                | Term::Let(_, first, second)
                | Term::LetInstance(first, second)
                | Term::Missing => {}
                | Term::OrElse(first, second) => {
                | Term::OwnUniverse
                | Term::Pair(first, second)
                | Term::Pi(_, first, second)
                | Term::Record(Fields(fields))
                | Term::Tactic(_, Fields(fields))
                | Term::Telescope(Fields(fields))
                | Term::UniverseAboveBothLevels
                }
                }
                }
            column: column.try_into().expect("a column fits in 32 bits"),
            for child in node.children_mut() {
            if let Term::Cases(module, _) = term {
            if let Term::Lambda(name, _)
            is_branch.then(|| mem::take(child))
            label.inspect(|label| label.hash(state));
            later.push(node);
            let is_branch = child.children_mut().next().is_some();
            let Some(term) = term else { continue };
            level: level.to_string(),
            location_id,
            match term {
            mem::discriminant(term).hash(state);
            name.to_string()
            pending.extend(term.take_branches());
            Term::Apply(..)
            Term::Apply(first, second)
            Term::Global(..)
            Term::Global(..)
            Term::Lambda(..) | Term::Project(..) | Term::Opened(_) => 1,
            Term::Lambda(_, only) | Term::Project(only, _) | Term::Opened(only) => {
            Term::RecordType(fields)
            Term::RecordType(fields)
            text: text.to_string(),
            unnamed()
            {
            | Term::Cases(_, fields)
            | Term::Cases(_, fields)
            | Term::Data(fields)
            | Term::Data(fields)
            | Term::Declared(fields) => ([None, None], Some(&mut fields.0)),
            | Term::Declared(fields) => fields.0.len(),
            | Term::GlobalAt(..)
            | Term::GlobalAt(..)
            | Term::Innermost(_)
            | Term::Innermost(_)
            | Term::InstancePi(..)
            | Term::InstancePi(_, first, second)
            | Term::InstancePi(name, ..)
            | Term::Let(..)
            | Term::Let(_, first, second)
            | Term::Let(name, ..)
            | Term::LetInstance(..)
            | Term::LetInstance(first, second)
            | Term::LevelNumber(_)
            | Term::LevelNumber(_)
            | Term::Local(_)
            | Term::Local(_)
            | Term::Missing => ([None, None], None),
            | Term::Missing => 0,
            | Term::Number(_)
            | Term::Number(_)
            | Term::OrElse(..) => 2,
            | Term::OrElse(first, second) => ([Some(first), Some(second)], None),
            | Term::OwnUniverse
            | Term::OwnUniverse
            | Term::Pair(..)
            | Term::Pair(first, second)
            | Term::Pi(..)
            | Term::Pi(_, first, second)
            | Term::Pi(name, ..)
            | Term::Record(fields)
            | Term::Record(fields)
            | Term::Snippet(_)
            | Term::Snippet(_)
            | Term::Tactic(_, fields)
            | Term::Tactic(_, fields)
            | Term::Tactic(name, _) = term
            | Term::Telescope(fields)
            | Term::Telescope(fields)
            | Term::Universe(_)
            | Term::Universe(_)
            | Term::UniverseAboveBothLevels
            | Term::UniverseAboveBothLevels
            | Term::UniverseAboveLevel(_)
            | Term::UniverseAboveLevel(_)
            | Term::UniverseAt(_)
            | Term::UniverseAt(_)
            | Term::UniverseOfBody
            | Term::UniverseOfBody
            | Term::Variable(_)
            | Term::Variable(_)
            }
            }
            }
            }
            }
        // A name to hash and then a term. Either may be absent.
        <[Term; 1]>::try_from(later).map_or(Term::Missing, |[only]| only)
        boxed.chain(fields.into_iter().flatten().map(|(_, child)| child))
        for mut node in self.0.into_iter().rev() {
        let (boxed, fields) = match self {
        let boxed = boxed.into_iter().flatten().map(|child| &mut **child);
        let mut later = Vec::new();
        let mut pending = vec![(None::<&String>, Some(self))];
        let mut pending = Vec::from_iter(self.take_branches());
        let name = if name.is_empty() {
        let unnamed = || format!("unnamed-{}", self.0.len() + 1);
        match self {
        self.0.push((name, term));
        self.0.push(node);
        self.children_mut().filter_map(|child| {
        Term::Apply(function.into(), argument.into())
        Term::Cases(module, fields)
        Term::Global(module, item.to_string())
        Term::GlobalAt(module, item.to_string(), levels)
        Term::InstancePi(name.to_string(), domain.into(), codomain.into())
        Term::Lambda(name.to_string(), body.into())
        Term::Let(name.to_string(), value.into(), body.into())
        Term::LetInstance(value.into(), body.into())
        Term::Number(u128::from(high) << 64 | u128::from(low))
        Term::Opened(ty.into())
        Term::OrElse(first.into(), second.into())
        Term::OwnUniverse
        Term::Pair(first.into(), second.into())
        Term::Pi(name.to_string(), domain.into(), codomain.into())
        Term::Project(record.into(), field.to_string())
        Term::Snippet(Snippet {
        Term::Tactic(name.to_string(), fields)
        Term::UniverseAboveBothLevels
        Term::UniverseOfBody
        Term::Variable(name.to_string())
        while let Some((label, term)) = pending.pop() {
        while let Some(mut term) = pending.pop() {
        }
        }
        }
        }
        } else {
        })
        })
        };
        };
    #[default]
    // These two may only be a definition's whole body, after its λs.
    /// `let instance _ = value in body`, which binds a variable.
    /// `Type ((κ ⊔ 𝓁) + 1)`, which gives a declared record a level parameter `κ` of its own.
    /// `Type (𝓁 + n)`, in a module that takes a level.
    /// `Type _`, where a body or a later argument decides it.
    /// `Type n`
    /// `Type κ`, in a definition whose sort is the next form, or whose body ends in this one.
    /// `⦃name : domain⦄ → codomain`. With an empty name it binds no variable. Only that kind may
    /// A binder named `_` counts too, though no snippet can name it.
    /// A bound variable. The outermost binder is number 0, in a definition's type and again in its body.
    /// A call of one of antt's tactics, with its list.
    /// A child that [`Preorder::finish`] replaces. A check refuses any that is left.
    /// A data type, whose parameters are those λs. Each field is a constructor and its type.
    /// A declared record, likewise. Its fields are binders for the later fields' types.
    /// A field with an empty name is named by its position, from `unnamed-1`.
    /// A function by cases. Each field is a constructor of this module, and its λs bind the
    /// A number that tells levels apart. The logic's is 0, `n` is `n + 1`, and a further level `m` has
    /// A record type whose fields are binders for the later fields' types.
    /// A term that an author wrote, starting at `column`.
    /// An item that a module exports, which may be this one.
    /// come before a declaration's parameters.
    /// constructor's arguments. A definition that is one, under its λs, may call itself on those.
    /// If the nodes aren't exactly one term's, the result has a `Term::Missing`.
    /// No field is in scope in another's type.
    /// Takes the children that have children too.
    /// The first, unless it is or applies a global that another module doesn't export.
    /// The innermost variable of this name.
    /// The nodes that follow replace its children.
    /// The same, at these further levels.
    /// The same, where the innermost binder is number 0.
    /// The type of a declared record's field `f`, such that `r.x` also finds `r.f.x`.
    /// the variable `m-number`, which a definition takes implicitly if it needs it.
    /// What it calls its module's level. If this is empty, it can't name it.
    Apply(Box<Term>, Box<Term>),
    Cases(Path, Fields),
    Data(Fields),
    Declared(Fields),
    fn drop(&mut self) {
    fn hash<H: Hasher>(&self, state: &mut H) {
    fn take_branches(&mut self) -> impl Iterator<Item = Term> {
    Global(Path, String),
    GlobalAt(Path, String, Levels),
    Innermost(usize),
    InstancePi(String, Box<Term>, Box<Term>),
    Lambda(String, Box<Term>),
    Let(String, Box<Term>, Box<Term>),
    LetInstance(Box<Term>, Box<Term>),
    LevelNumber(Level),
    Local(usize),
    Missing,
    Number(u128),
    Opened(Box<Term>),
    OrElse(Box<Term>, Box<Term>),
    OwnUniverse,
    Pair(Box<Term>, Box<Term>),
    Pi(String, Box<Term>, Box<Term>),
    Project(Box<Term>, String),
    pub fn apply(function: Term, argument: Term) -> Term {
    pub fn cases(module: Path, fields: Fields) -> Term {
    pub fn finish(self) -> Term {
    pub fn global(module: Path, item: &str) -> Term {
    pub fn global_at(module: Path, item: &str, levels: Levels) -> Term {
    pub fn instance_pi(name: &str, domain: Term, codomain: Term) -> Term {
    pub fn lambda(name: &str, body: Term) -> Term {
    pub fn let_in(name: &str, value: Term, body: Term) -> Term {
    pub fn let_instance(value: Term, body: Term) -> Term {
    pub fn number(high: u64, low: u64) -> Term {
    pub fn opened(ty: Term) -> Term {
    pub fn or_else(first: Term, second: Term) -> Term {
    pub fn own_universe() -> Term {
    pub fn pair(first: Term, second: Term) -> Term {
    pub fn pi(name: &str, domain: Term, codomain: Term) -> Term {
    pub fn project(record: Term, field: &str) -> Term {
    pub fn push(&mut self, name: &str, term: Term) {
    pub fn push(&mut self, node: Term) {
    pub fn snippet(text: &str, column: usize, location_id: u32, level: &str) -> Term {
    pub fn tactic(name: &str, fields: Fields) -> Term {
    pub fn universe_above_both_levels() -> Term {
    pub fn universe_of_body() -> Term {
    pub fn variable(name: &str) -> Term {
    pub(crate) column: u32,
    pub(crate) fn child_count(&self) -> usize {
    pub(crate) fn children_mut(&mut self) -> impl Iterator<Item = &mut Term> {
    pub(crate) level: String,
    pub(crate) location_id: u32,
    pub(crate) text: String,
    Record(Fields),
    RecordType(Fields),
    Snippet(Snippet),
    Tactic(String, Fields),
    Telescope(Fields),
    Universe(u32),
    UniverseAboveBothLevels,
    UniverseAboveLevel(u32),
    UniverseAt(Level),
    UniverseOfBody,
    Variable(String),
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
    }
    }
    }
    }
    }
#[derive(Clone, Default, PartialEq, Eq)]
#[derive(Clone, Default, PartialEq, Eq)]
#[derive(Clone, Hash, PartialEq, Eq, PartialOrd, Ord)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The terms that a host can generate.
///
/// A term of the surface language, so antt infers its implicit arguments.
/// A term that a host sends one node at a time, each before its children.
/// Cloning and comparing recurse, so they are only for a node without its children.
/// Writes what a derived impl would.
impl Drop for Term {
impl Fields {
impl Hash for Term {
impl Preorder {
impl Term {
pub enum Term {
pub struct Fields(pub(crate) Vec<(String, Term)>);
pub struct Preorder(Vec<Term>);
pub struct Snippet {
use crate::levels::Level;
use crate::levels::Levels;
use crate::project::Path;
use std::hash::Hash;
use std::hash::Hasher;
use std::mem;
}
}
}
}
}
}
}
