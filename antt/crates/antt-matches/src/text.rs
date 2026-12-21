// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The text as a type (4.1, 11.1, 19.1).
//!
//! What must be chosen is chosen from the text and the declarations (1.2, P4). This crate cannot
//! name the elaborator's syntax tree, so it defines its own small one. The elaborator translates
//! scoped clauses into these types; nothing here holds a value, a name or a string. A name is a
//! number that scope checking gave ([`PatVar`]), and a span ([`Types::At`]) stands for the words.

use std::ops::Deref;
use std::rc::Rc;

use crate::sem::Types;

/// The trees that stand directly under a tree, behind one counted pointer.
///
/// A pattern, a call's text, a declared target and an opened field nest as deep as a front end or a
/// declaration makes them: deeper, it may be, than the thread that copies or frees them has stack for.
/// The `Clone` and the `Drop` that the compiler writes for a tree call themselves at each level, and
/// neither can refuse. So a copy of such a tree copies these pointers and goes no deeper; and each of
/// the four types ([`Pat`], [`CallArg`], [`crate::sem::Place`], [`crate::state::FieldNow`]) has a
/// `Drop` written by hand that frees by a work list ([`Kids::let_go`]). A type with a `Drop` cannot be
/// taken apart by value; they are read by reference.
///
/// It reads as a slice. It is made from a `Vec`, by `.into()` or by `.collect()`.
pub struct Kids<X>(Rc<Vec<X>>);

impl<X> Kids<X> {
    /// An empty list of trees.
    pub fn none() -> Kids<X> {
        Kids(Rc::new(Vec::new()))
    }

    /// For a `Drop` by a work list: if nobody else holds these trees, they go onto the list, and none
    /// is left here for the compiler's own drop to go down into. If somebody does, they stay: the
    /// pointer's drop then only counts down.
    pub fn let_go(&mut self, todo: &mut Vec<X>) {
        if let Some(kids) = Rc::get_mut(&mut self.0) {
            todo.append(kids);
        }
    }
}

impl<X: Clone> Kids<X> {
    /// To change them: a copy of this one level is made first if somebody else holds them.
    pub fn make_mut(&mut self) -> &mut Vec<X> {
        Rc::make_mut(&mut self.0)
    }
}

impl<X> Clone for Kids<X> {
    fn clone(&self) -> Self {
        Kids(self.0.clone())
    }
}

impl<X> Deref for Kids<X> {
    type Target = [X];

    fn deref(&self) -> &[X] {
        &self.0
    }
}

impl<X> From<Vec<X>> for Kids<X> {
    fn from(kids: Vec<X>) -> Self {
        Kids(Rc::new(kids))
    }
}

impl<X> FromIterator<X> for Kids<X> {
    fn from_iter<I: IntoIterator<Item = X>>(kids: I) -> Self {
        Kids(Rc::new(kids.into_iter().collect()))
    }
}

impl<'a, X> IntoIterator for &'a Kids<X> {
    type Item = &'a X;
    type IntoIter = std::slice::Iter<'a, X>;

    fn into_iter(self) -> Self::IntoIter {
        self.0.iter()
    }
}

/// A clause of the function, or a case of a local `elim`: its position in the text, from 0.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct ClauseId(pub u32);

/// A call of the function in some clause's body: its number in the whole declaration, from 0.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct CallId(pub u32);

/// A function of a `mutual` block: its position in the block, from 0 (11.9).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct FunctionId(pub u32);

/// A variable that a clause's left-hand side binds, as scope checking numbers it within that
/// clause. Two occurrences of one name on a left-hand side have one number: so is 4.1's `NonLinear`
/// found. "A name counts as a pattern's variable only where scope checking refers it to that
/// binder" (11.1).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct PatVar(pub u32);

/// A pattern (4.1). There is no absurd pattern and no dot pattern.
pub enum Pat<T: Types> {
    /// A variable.
    Variable {
        /// Which.
        name: PatVar,
        /// Where it is written.
        at: T::At,
    },
    /// A blank: a `_`, or an implicit that is not written (then `at` is the place where it would
    /// stand).
    Blank {
        /// Where.
        at: T::At,
        /// A `pattern abbrev` put it there, for what the rest of the pattern determines (11.2).
        determined: bool,
    },
    /// A constructor applied to patterns.
    Con {
        /// The constructors that scope checking found for the name: a constructor's name can be
        /// overloaded, and is resolved by the type at the split, by
        /// [`crate::sem::Declared::pick`] (4.6, 18.7).
        cons: Vec<T::Con>,
        /// The explicit arguments as written, a path constructor's dimensions last (11.1). Their
        /// number is held to the declaration at the split (4.6).
        explicit: Kids<Pat<T>>,
        /// The implicit arguments that are written, `{z}` or `{z = p}`.
        named: Kids<Named<T>>,
        /// The whole pattern's span.
        at: T::At,
    },
    /// A tuple of patterns, or a record's pattern (8.1).
    Tuple {
        /// The parts, as written.
        parts: Kids<Pat<T>>,
        /// The field at which each stands.
        labels: Labels<T>,
        /// The whole pattern's span.
        at: T::At,
    },
    /// A dimension's name or blank, where scope checking has bound it as a dimension: at a path
    /// constructor's dimensions, and at a column whose binder is written `(i : 𝕀)`.
    Dimension {
        /// The name; none at a blank.
        name: Option<PatVar>,
        /// Where.
        at: T::At,
    },
    /// `(r → h)`: a field's pattern with a name for its hypothesis (12.4). In a function's clause
    /// it is refused (4.1: "A clause names no hypothesis").
    WithHypothesis {
        /// r.
        field: Rc<Pat<T>>,
        /// h; none where the text writes a blank for it, which 12.4 reads as r alone.
        hypothesis: Option<PatVar>,
        /// h's span.
        at: T::At,
    },
}

impl<T: Types> Clone for Pat<T> {
    fn clone(&self) -> Self {
        match self {
            Pat::Variable { name, at } => Pat::Variable {
                name: *name,
                at: *at,
            },
            Pat::Blank { at, determined } => Pat::Blank {
                at: *at,
                determined: *determined,
            },
            Pat::Con {
                cons,
                explicit,
                named,
                at,
            } => Pat::Con {
                cons: cons.clone(),
                explicit: explicit.clone(),
                named: named.clone(),
                at: *at,
            },
            Pat::Tuple { parts, labels, at } => Pat::Tuple {
                parts: parts.clone(),
                labels: labels.clone(),
                at: *at,
            },
            Pat::Dimension { name, at } => Pat::Dimension {
                name: *name,
                at: *at,
            },
            Pat::WithHypothesis {
                field,
                hypothesis,
                at,
            } => Pat::WithHypothesis {
                field: field.clone(),
                hypothesis: *hypothesis,
                at: *at,
            },
        }
    }
}

impl<T: Types> Pat<T> {
    /// A blank that nothing is known to determine.
    pub fn blank(at: T::At) -> Self {
        Pat::Blank {
            at,
            determined: false,
        }
    }

    /// The pattern's span.
    pub fn at(&self) -> T::At {
        match self {
            Pat::Variable { at, .. }
            | Pat::Blank { at, .. }
            | Pat::Con { at, .. }
            | Pat::Tuple { at, .. }
            | Pat::Dimension { at, .. }
            | Pat::WithHypothesis { at, .. } => *at,
        }
    }

    /// Whether a constraint against it is *solved* (4.2): a variable, a blank, or a dimension; and
    /// `(r → h)` if r is.
    pub fn is_solved(&self) -> bool {
        let mut p = self;
        while let Pat::WithHypothesis { field, .. } = p {
            p = field;
        }
        matches!(
            p,
            Pat::Variable { .. } | Pat::Blank { .. } | Pat::Dimension { .. }
        )
    }

    /// For the `Drop`: the patterns directly under this one go onto the list, where nobody else holds
    /// them.
    fn let_go(&mut self, todo: &mut Vec<Pat<T>>) {
        match self {
            Pat::Variable { .. } | Pat::Blank { .. } | Pat::Dimension { .. } => {}
            Pat::Con {
                explicit, named, ..
            } => {
                explicit.let_go(todo);
                let mut by_name = Vec::new();
                named.let_go(&mut by_name);
                todo.extend(by_name.into_iter().map(|n| n.pat));
            }
            Pat::Tuple { parts, .. } => parts.let_go(todo),
            Pat::WithHypothesis { field, at, .. } => {
                if let Some(field) = Rc::get_mut(field) {
                    todo.push(std::mem::replace(field, Pat::blank(*at)));
                }
            }
        }
    }
}

/// Freed by a loop ([`Kids`]).
impl<T: Types> Drop for Pat<T> {
    fn drop(&mut self) {
        // (a leaf allocates nothing)
        if matches!(
            self,
            Pat::Variable { .. } | Pat::Blank { .. } | Pat::Dimension { .. }
        ) {
            return;
        }
        let mut todo = Vec::new();
        self.let_go(&mut todo);
        while let Some(mut p) = todo.pop() {
            p.let_go(&mut todo);
        }
    }
}

/// An implicit argument that the text writes by name: `{z}` or `{z = p}` (4.1, 4.6).
pub struct Named<T: Types> {
    /// Which binder the name is, from 0. The translation looks the name up. **In a clause:** one
    /// entry, a position in [`Function::binders`]; the translation has refused a name that is not
    /// there. **In a constructor pattern or a call's constructor:** one entry for each candidate, in
    /// the candidates' order: a position among all that constructor's fields, or `None` if it has no
    /// implicit field of that name, which 4.6 refuses once the candidate is picked.
    pub positions: Vec<Option<usize>>,
    /// The name's span.
    pub name_at: T::At,
    /// p; for `{z}`, the variable z.
    pub pat: Pat<T>,
    /// How many EXPLICIT patterns are written before it in the pattern, or the clause, that writes it. The explicit and
    /// the named patterns are kept apart, so this is all that is left of the order between them: 4.6 holds it to the
    /// type's order ("`{x = p}` takes the next implicit binder named x before the next explicit one").
    pub after: usize,
    /// The text does not write it: the translation names a field that a constructor pattern passes over. It stands behind
    /// what the text writes, is held to no order, and is dropped at a candidate that has no such field.
    pub passed_over: bool,
}
clone_struct!(Named {
    positions,
    name_at,
    pat,
    after,
    passed_over
});

/// What a clause's body is, as far as the tree may read it (2.8).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Body {
    /// The WHOLE body is `elim y [ ]`, y a pattern variable of the clause (4.8).
    ElimOfNoCase(PatVar),
    /// Anything else.
    Term,
}

/// A clause `f p̄ = e`, or a case `c p̄ ↦ e` of a local `elim` (4.1, section 12).
pub struct Clause<T: Types> {
    /// Its position in the text.
    pub id: ClauseId,
    /// Its span.
    pub at: T::At,
    /// The explicit patterns, in order.
    pub explicit: Vec<Pat<T>>,
    /// The implicit binders that it writes.
    pub named: Vec<Named<T>>,
    /// What its body is.
