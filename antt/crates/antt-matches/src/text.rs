
























































                    todo.push(std::mem::replace(field, Pat::blank(*at)));
                at,
                at,
                at: *at,
                at: *at,
                at: *at,
                at: *at,
                at: *at,
                at: *at,
                cons,
                cons,
                cons: cons.clone(),
                cons: cons.clone(),
                determined: *determined,
                explicit,
                explicit,
                explicit, named, ..
                explicit, named, ..
                explicit.let_go(todo);
                explicit.let_go(todo);
                explicit: explicit.clone(),
                explicit: explicit.clone(),
                field,
                field: field.clone(),
                hypothesis,
                hypothesis: *hypothesis,
                if let Some(field) = Rc::get_mut(field) {
                labels: labels.clone(),
                let mut by_name = Vec::new();
                let mut by_name = Vec::new();
                name: *name,
                name: *name,
                named,
                named,
                named.let_go(&mut by_name);
                named.let_go(&mut by_name);
                named: named.clone(),
                named: named.clone(),
                parts: parts.clone(),
                todo.extend(by_name.into_iter().map(|n| n.1));
                todo.extend(by_name.into_iter().map(|n| n.pat));
                }
            (FieldLabel::Place(i), FieldLabel::Place(j)) => i == j,
            (FieldLabel::Word(f), FieldLabel::Word(g)) => f == g,
            (PatStep::Con(c, i), PatStep::Con(d, j)) => c == d && i == j,
            (PatStep::Tuple(_, f), PatStep::Tuple(_, g)) => f == g,
            // (as a rule the fields stand in the order in which the step was made)
            _ => false,
            _ => false,
            _ => parts.get(step.position(parts.len(), |k| self.nth(k))?),
            a.let_go(&mut todo);
            at,
            CallArg::Again(it) => CallArg::Again(it.clone()),
            CallArg::Blank => CallArg::Blank,
            CallArg::Blank | CallArg::Variable(..) | CallArg::Local | CallArg::Other => {}
            CallArg::Con {
            CallArg::Con {
            CallArg::Con { .. } | CallArg::Tuple(..) | CallArg::Again(_)
            CallArg::Local => CallArg::Local,
            CallArg::Other => CallArg::Other,
            CallArg::Tuple(args, labels) => CallArg::Tuple(args.clone(), labels.clone()),
            CallArg::Tuple(parts, _) | CallArg::Again(parts) => parts.let_go(todo),
            CallArg::Variable(x, n) => CallArg::Variable(*x, *n),
            column,
            column: self.column,
            determined: false,
            p = field;
            p,
            p.let_go(&mut todo);
            Pat::Blank { at, determined } => Pat::Blank {
            Pat::Con {
            Pat::Con {
            Pat::Dimension { name, at } => Pat::Dimension {
            Pat::Tuple { parts, .. } => parts.let_go(todo),
            Pat::Tuple { parts, labels, at } => Pat::Tuple {
            Pat::Variable { .. } | Pat::Blank { .. } | Pat::Dimension { .. }
            Pat::Variable { .. } | Pat::Blank { .. } | Pat::Dimension { .. }
            Pat::Variable { .. } | Pat::Blank { .. } | Pat::Dimension { .. } => {}
            Pat::Variable { at, .. }
            Pat::Variable { name, at } => Pat::Variable {
            Pat::WithHypothesis {
            Pat::WithHypothesis { field, at, .. } => {
            path: Rc::new([]),
            path: self.path.iter().copied().chain([step]).collect(),
            PatStep::Con(..) => None,
            PatStep::Con(_, k) => Some(k),
            PatStep::Tuple(k, its) => (k..n.min(k + 1)).chain(0..n).find(|j| label(*j) == its),
            rest: false,
            rest: false,
            rest: self.rest,
            return;
            return;
            self,
            self,
            todo.append(kids);
            written: None,
            written: self.written.clone(),
            written: Some(labels.into_iter().collect()),
            | Pat::Blank { at, .. }
            | Pat::Con { at, .. }
            | Pat::Dimension { at, .. }
            | Pat::Tuple { at, .. }
            | Pat::WithHypothesis { at, .. } => *at,
            }
            }
            }
            } => CallArg::Con {
            } => Pat::Con {
            } => Pat::WithHypothesis {
            } => {
            } => {
            },
            },
            },
            },
            },
            },
            },
        &self.0
        (self.part(parts, step).map(Some)).or(left_out.then_some(None))
        (self.written()).map_or(FieldLabel::Place(k), |labels| labels[k].0)
        )
        ) {
        ) {
        // (a leaf allocates nothing)
        /// [`crate::sem::Declared::pick`] (4.6, 18.7).
        /// A `pattern abbrev` put it there, for what the rest of the pattern determines (11.2).
        /// fields (as [`Named::positions`]), and the argument. One that is left out is a blank.
        /// h's span.
        /// h; none where the text writes a blank for it, which 12.4 reads as r alone.
        /// number is held to the declaration at the split (4.6).
        /// overloaded, and is resolved by the type at the split, by
        /// r.
        /// The candidates.
        /// The constructors that scope checking found for the name: a constructor's name can be
        /// The explicit arguments as written, a path constructor's dimensions last (11.1). Their
        /// The explicit arguments.
        /// The field at which each stands.
        /// The implicit arguments that are written, `{z}` or `{z = p}`.
        /// The implicit arguments that are written: for each, its position among each candidate's
        /// The name; none at a blank.
        /// The parts, as written.
        /// The whole pattern's span.
        /// The whole pattern's span.
        /// Where it is written.
        /// Where.
        /// Where.
        /// Which.
        at: T::At,
        at: T::At,
        at: T::At,
        at: T::At,
        at: T::At,
        at: T::At,
        cons: Vec<T::Con>,
        cons: Vec<T::Con>,
        determined: bool,
        explicit: Kids<CallArg<T>>,
        explicit: Kids<Pat<T>>,
        field: Rc<Pat<T>>,
        hypothesis: Option<PatVar>,
        if !matches!(
        if let Some(kids) = Rc::get_mut(&mut self.0) {
        if matches!(
        Kids(Rc::new(kids))
        Kids(Rc::new(kids.into_iter().collect()))
        Kids(Rc::new(Vec::new()))
        Kids(self.0.clone())
        Labels {
        Labels {
        Labels {
        Labels { rest, ..self }
        labels: Labels<T>,
        let left_out = self.rest && matches!(step, PatStep::Tuple(..));
        let mut p = self;
        let mut todo = Vec::new();
        let mut todo = Vec::new();
        match (self, other) {
        match (self, other) {
        match self {
        match self {
        match self {
        match self {
        match self {
        match self {
        match step {
        matches!(
        name: Option<PatVar>,
        name: PatVar,
        named: Kids<(Vec<Option<usize>>, CallArg<T>)>,
        named: Kids<Named<T>>,
        parts: Kids<Pat<T>>,
        Pat::Blank {
        PatPlace {
        PatPlace {
        PatStep::Tuple(k, self.nth(k))
        Rc::make_mut(&mut self.0)
        self.0.iter()
        self.let_go(&mut todo);
        self.let_go(&mut todo);
        self.rest
        self.written.as_deref()
        while let Pat::WithHypothesis { field, .. } = p {
        while let Some(mut a) = todo.pop() {
        while let Some(mut p) = todo.pop() {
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
    /// "One pool beneath a higher inductive type" (11.3): one for each split above on a variable
    /// [`Self::part`], or `Some(None)` if `..` stands for it.
    /// `(r → h)` if r is.
    /// `(r → h)`: a field's pattern with a name for its hypothesis (12.4). In a function's clause
    /// `(x : A) →`: a clause has a pattern for it.
    /// `.f`: a field of a record, by its position in the type and by its label. A text is read by the label, and two steps
    /// `[φ] →`: never written in a pattern; brought in silently.
    /// `c.k`: field k of constructor c, a path constructor's dimensions counting as its last
    /// `{x : A} →`: a clause writes it by name, or not at all.
    /// A bare column.
    /// A blank that nothing is known to determine.
    /// A blank: a `_`, an implicit left out, or a hole (16.6 (c)). It reads as the pattern again.
    /// A blank: a `_`, or an implicit that is not written (then `at` is the place where it would
    /// A constructor applied to patterns.
    /// A constructor applied, as the call writes it: shaped as [`Pat::Con`] is. 11.2's "constructor for
    /// A dimension's name or blank, where scope checking has bound it as a dimension: at a path
    /// A function's clauses (section 4).
    /// A local `elim` (section 12).
    /// A numeral.
    /// A pattern's variable, by its binder, applied to this many arguments: more than none for a
    /// A tuple of patterns, or a record's pattern (8.1).
    /// A tuple's.
    /// A tuple, or a record's value.
    /// A variable that a case of a local `elim` binds, on a variable of the clause or on another such variable. It reads as [`CallArg::Other`]
    /// A variable.
    /// An argument of a `pattern abbrev` where it stands again: one text, which the rest of the call determines (11.2).
    /// An empty list of trees.
    /// Any other.
    /// Anything else.
    /// Anything else: `r|π` is undefined from here down.
    /// are one if their labels are. The position holds in the pattern's type alone, and, if the step is made from a text alone, in that text.
    /// constructor" reads: the pattern's constructor is among the candidates.
    /// constructor's dimensions, and at a column whose binder is written `(i : 𝕀)`.
    /// deep.
    /// entry, a position in [`Function::binders`]; the translation has refused a name that is not
    /// everywhere; a refusal says it (12.6; `NotStructural`'s `bound_by_a_local_elim`).
    /// fields.
    /// For a `Drop` by a work list: if nobody else holds these trees, they go onto the list, and none
    /// for a local `elim`, which may have no case at all (`elim e [ ]`), it is 1.
    /// For the `Drop`: the patterns directly under this one go onto the list, where nobody else holds
    /// How many explicit patterns a clause is to have. The translation fills it: from the clauses;
    /// How many EXPLICIT patterns are written before it in the pattern, or the clause, that writes it. The explicit and
    /// implicit field of that name, which 4.6 refuses once the candidate is picked.
    /// is left here for the compiler's own drop to go down into. If somebody does, they stay: the
    /// it is refused (4.1: "A clause names no hypothesis").
    /// Its position in the text.
    /// Its span.
    /// Its span.
    /// list's end, a Π that only evaluation shows, is explicit.
    /// None of a tuple.
    /// Of which function of the block.
    /// One for each column, implicit positions included; a column that the call leaves out, being
    /// p; for `{z}`, the variable z.
    /// part `z t̄` of an infinitary field (11.2).
    /// pointer's drop then only counts down.
    /// read as its η-expansion, is [`CallArg::Other`]. Arguments beyond the columns are not here.
    /// stand).
    /// that is still open holds its place, a state is copied at every case, and a path is as long as the patterns are
    /// The calls of the function, or of the block's functions, in its body and its `where` block.
    /// the candidates' order: a position among all that constructor's fields, or `None` if it has no
    /// The clauses. A function has at least one (4.1); a local `elim` may have none.
    /// The column, from 0.
    /// The declaration's span.
    /// The declared type `Π Θ. C`, read by head forms, one Π at a time (3.8).
    /// The explicit patterns, in order.
    /// The implicit binders that it writes.
    /// The label of part k.
    /// The leading binders of the declared telescope AS WRITTEN, one for each. A binder beyond the
    /// The name's span.
    /// the named patterns are kept apart, so this is all that is left of the order between them: 4.6 holds it to the
    /// The one of `parts`, which have these labels, to which `step` leads.
    /// The path. It is shared by all the copies of the place: every entry of Δ, every row of a record and every pattern
    /// The pattern's span.
    /// The position to which it leads; at a record, among `n` fields of which the k-th has `label(k)`.
    /// The same labels, with `..` behind them if `rest`.
    /// The split, by its number in the state's records ([`crate::state::NodeId`]'s number).
    /// The statement of a clause (section 13).
    /// The step to part k.
    /// The text does not write it: the translation names a field that a constructor pattern passes over. It stands behind
    /// The union of what is left in its cases.
    /// The WHOLE body is `elim y [ ]`, y a pattern variable of the clause (4.8).
    /// them.
    /// there. **In a constructor pattern or a call's constructor:** one entry for each candidate, in
    /// This place followed by a step.
    /// Those that stand in clauses beneath this node.
    /// To change them: a copy of this one level is made first if somebody else holds them.
    /// type's order ("`{x = p}` takes the next implicit binder named x before the next explicit one").
    /// What its body is.
    /// what the text writes, is held to no order, and is dropped at a candidate that has no such field.
    /// Whether a constraint against it is *solved* (4.2): a variable, a blank, or a dimension; and
    /// Whether they end in `..`, which is a blank at each field that has no label here.
    /// Which binder the name is, from 0. The translation looks the name up. **In a clause:** one
    /// Which call.
    /// Which function of its block; 0 where it is declared alone.
    /// whose data type has a path constructor, outermost first.
    after,
    Again(Kids<CallArg<T>>),
    at,
    Blank {
    Blank,
    body,
    calls
    Clauses,
    Con {
    Con {
    Con(T::Con, usize),
    Constraint,
    Dimension {
    ElimOfNoCase(PatVar),
    Explicit,
    explicit,
    fn clone(&self) -> Self {
    fn clone(&self) -> Self {
    fn clone(&self) -> Self {
    fn clone(&self) -> Self {
    fn deref(&self) -> &[X] {
    fn drop(&mut self) {
    fn drop(&mut self) {
    fn eq(&self, other: &Self) -> bool {
    fn eq(&self, other: &Self) -> bool {
    fn from(kids: Vec<X>) -> Self {
    fn from_iter<I: IntoIterator<Item = (FieldLabel<T>, T::At)>>(labels: I) -> Self {
    fn from_iter<I: IntoIterator<Item = X>>(kids: I) -> Self {
    fn into_iter(self) -> Self::IntoIter {
    fn let_go(&mut self, todo: &mut Vec<CallArg<T>>) {
    fn let_go(&mut self, todo: &mut Vec<Pat<T>>) {
    id,
    Implicit,
    Local,
    LocalElim,
    name_at,
    named,
    Other,
    passed_over
    pat,
    Place(usize),
    positions,
    pub after: usize,
    pub args: Vec<CallArg<T>>,
    pub at: T::At,
    pub at: T::At,
    pub at: T::At,
    pub binders: Vec<Plicity>,
    pub body: Body,
    pub calls: Vec<Call<T>>,
    pub calls: Vec<CallId>,
    pub clauses: Vec<Clause<T>>,
    pub column: usize,
    pub explicit: usize,
    pub explicit: Vec<Pat<T>>,
    pub fn at(&self) -> T::At {
    pub fn blank(at: T::At) -> Self {
    pub fn column(column: usize) -> PatPlace<T> {
    pub fn is_solved(&self) -> bool {
    pub fn let_go(&mut self, todo: &mut Vec<X>) {
    pub fn make_mut(&mut self) -> &mut Vec<X> {
    pub fn none() -> Kids<X> {
    pub fn nth(&self, k: usize) -> FieldLabel<T> {
    pub fn part<'a, X>(&self, parts: &'a [X], step: PatStep<T>) -> Option<&'a X> {
    pub fn part_or_rest<'a, X>(&self, parts: &'a [X], step: PatStep<T>) -> Option<Option<&'a X>> {
    pub fn places() -> Self {
    pub fn position(self, n: usize, label: impl Fn(usize) -> FieldLabel<T>) -> Option<usize> {
    pub fn rest(&self) -> bool {
    pub fn step(&self, k: usize) -> PatStep<T> {
    pub fn then(&self, step: PatStep<T>) -> PatPlace<T> {
    pub fn with_a_rest(self, rest: bool) -> Self {
    pub fn written(&self) -> Option<&[(FieldLabel<T>, T::At)]> {
    pub id: CallId,
    pub id: ClauseId,
    pub id: FunctionId,
    pub name_at: T::At,
    pub named: Vec<Named<T>>,
    pub node: u32,
    pub of: FunctionId,
    pub own: Vec<CallId>,
    pub passed_over: bool,
    pub pat: Pat<T>,
    pub path: Rc<[PatStep<T>]>,
    pub pools: Vec<Pool>,
    pub positions: Vec<Option<usize>>,
    pub ty: T::V,
    rest: bool,
    Statement,
    Term,
    Tuple {
    Tuple(Kids<CallArg<T>>, Labels<T>),
    Tuple(usize, FieldLabel<T>),
    type IntoIter = std::slice::Iter<'a, X>;
    type Item = &'a X;
    type Target = [X];
    Variable {
    Variable(PatVar, usize),
    WithHypothesis {
    Word(T::Field),
    written: Option<Rc<[(FieldLabel<T>, T::At)]>>,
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
    }
    }
    }
    }
    },
    },
    },
    },
    },
    },
    },
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug, Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! name the elaborator's syntax tree, so it defines its own small one. The elaborator translates
//! number that scope checking gave ([`PatVar`]), and a span ([`Types::At`]) stands for the words.
//! scoped clauses into these types; nothing here holds a value, a name or a string. A name is a
//! The text as a type (4.1, 11.1, 19.1).
//! What must be chosen is chosen from the text and the declarations (1.2, P4). This crate cannot
///
///
/// 11.3's S: the calls not yet served, as a node's search sees them.
/// [`crate::state::TargetPlace`].
/// `Drop` written by hand that frees by a work list ([`Kids::let_go`]). A type with a `Drop` cannot be
/// A call as text (11.1): an occurrence of the function's name with the arguments that the text
/// A call of the function in some clause's body: its number in the whole declaration, from 0.
/// A call's text at a place, as far as 11.1 and 11.2 read it: down through constructors and tuples
/// A clause `f p̄ = e`, or a case `c p̄ ↦ e` of a local `elim` (4.1, section 12).
/// A clause of the function, or a case of a local `elim`: its position in the text, from 0.
/// A function of a `mutual` block: its position in the block, from 0 (11.9).
/// A pattern (4.1). There is no absurd pattern and no dot pattern.
/// A pattern place π (11.1): a column followed by a path of steps, as the patterns write them.
/// A pattern, a call's text, a declared target and an opened field nest as deep as a front end or a
/// A step of a pattern place (11.1).
/// A variable that a clause's left-hand side binds, as scope checking numbers it within that
/// An implicit argument that the text writes by name: `{z}` or `{z = p}` (4.1, 4.6).
/// as the call writes them.
/// binder" (11.1).
/// clause. Two occurrences of one name on a left-hand side have one number: so is 4.1's `NonLinear`
/// declaration makes them: deeper, it may be, than the thread that copies or frees them has stack for.
/// found. "A name counts as a pattern's variable only where scope checking refers it to that
/// Freed by a loop ([`Kids`]).
/// Freed by a loop ([`Kids`]).
/// gives it. A named hypothesis is one too: `λ w̄. self {_ …} (r w̄)` (12.4).
/// go together to `tree::compile_block` (11.9).
/// How a binder of the declared telescope is written (3.8). A Π's value says nothing of it, and two
/// It reads as a slice. It is made from a `Vec`, by `.into()` or by `.collect()`.
/// neither can refuse. So a copy of such a tree copies these pointers and goes no deeper; and each of
/// parts stand at `0`, `1`, … (8.1).
/// Section 3's target place, a position in a constructor's declared target, is another thing:
/// taken apart by value; they are read by reference.
/// that stands after the split variable's place in Δ.
/// The `Clone` and the `Drop` that the compiler writes for a tree call themselves at each level, and
/// the four types ([`Pat`], [`CallArg`], [`crate::sem::Place`], [`crate::state::FieldNow`]) has a
/// The input (4.1): a function `f {ℓ̄} : Π Θ. C` with its clauses. The functions of a `mutual` block
/// The label of a record's field (8.1).
/// The labels of a record's parts, in the parts' order, each with the text that it comes from. A tuple has none: its
/// The trees that stand directly under a tree, behind one counted pointer.
/// types that convert can be written otherwise: it is a fact of the signature's text.
/// What a clause's body is, as far as the tree may read it (2.8).
/// What is left in ALL the cases of a split at a higher inductive type (11.3): S, for every candidate
/// Which form of text a match is (18.2, `Of.form`).
clone_struct!(Call { id, at, of, args });
clone_struct!(Clause {
clone_struct!(Named {
clone_struct!(PatPlace { column, path });
copy_type!(FieldLabel);
copy_type!(PatStep);
impl<'a, X> IntoIterator for &'a Kids<X> {
impl<T: Types> CallArg<T> {
impl<T: Types> Clone for CallArg<T> {
impl<T: Types> Clone for Labels<T> {
impl<T: Types> Clone for Pat<T> {
impl<T: Types> Drop for CallArg<T> {
impl<T: Types> Drop for Pat<T> {
impl<T: Types> FromIterator<(FieldLabel<T>, T::At)> for Labels<T> {
impl<T: Types> Labels<T> {
impl<T: Types> PartialEq for FieldLabel<T> {
impl<T: Types> PartialEq for PatStep<T> {
impl<T: Types> Pat<T> {
impl<T: Types> PatPlace<T> {
impl<T: Types> PatStep<T> {
impl<X: Clone> Kids<X> {
impl<X> Clone for Kids<X> {
impl<X> Deref for Kids<X> {
impl<X> From<Vec<X>> for Kids<X> {
impl<X> FromIterator<X> for Kids<X> {
impl<X> Kids<X> {
pub enum Body {
pub enum CallArg<T: Types> {
pub enum FieldLabel<T: Types> {
pub enum Form {
pub enum Pat<T: Types> {
pub enum PatStep<T: Types> {
pub enum Plicity {
pub struct Call<T: Types> {
pub struct CallId(pub u32);
pub struct Clause<T: Types> {
pub struct ClauseId(pub u32);
pub struct Function<T: Types> {
pub struct FunctionId(pub u32);
pub struct Kids<X>(Rc<Vec<X>>);
pub struct Labels<T: Types> {
pub struct Named<T: Types> {
pub struct PatPlace<T: Types> {
pub struct PatVar(pub u32);
pub struct Pool {
pub struct Unserved {
use crate::sem::Types;
use std::ops::Deref;
use std::rc::Rc;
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
}
}
}
}
}
}
}
});
});
