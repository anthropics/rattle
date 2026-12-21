// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The walk that holds a term to the grammar of raw terms (`docs/kernel/raw-terms.md`): bound variables of the right class, items that
//! exist, levels in scope. It types nothing.

use crate::data::{ConDecl, DataDecl, PathCon};
use crate::error::{Error, ErrorKind};
use crate::eval::Ev;
use crate::level::Level;
use crate::store::Tables;
use crate::syntax::{ConRef, SortRef, Terms, Tm, TmId};
use crate::value::Store;

mod met;
mod reads;
pub(crate) use met::Met;

type R<T> = Result<T, Error>;

/// The class of a variable, which its binder writes (`docs/kernel/raw-terms.md`, section 2).
#[derive(Clone, Copy, PartialEq, Eq)]
enum Class {
    Dim,
    Cof,
    Proof,
    Term,
}

impl Class {
    /// Of the variable that a Π over the domain `a` binds: what `a`'s text shows.
    fn of_domain(ts: &Terms, a: TmId) -> Class {
        match ts.get(a) {
            Tm::IType => Class::Dim,
            Tm::CofType => Class::Cof,
            Tm::PrfType(_) => Class::Proof,
            _ => Class::Term,
        }
    }
}

/// What a place in a raw term asks for (`docs/kernel/raw-terms.md`, section 2).
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Place {
    /// r: `0`, `1` or a dimension variable.
    Dim,
    /// φ: a cofibration.
    Cof,
    /// φ, as a part of a cofibration that is an argument.
    CofInArg,
    /// t: a term. A Kan type is one.
    Term,
    /// K: a term, or a pretype by its shape.
    Classifier,
    /// D: those, and the binder sorts `𝕀`, `𝔽`, `[φ]`.
    Domain,
    /// N: a term, a dimension, a cofibration or `*`.
    Arg,
    /// S: a data sort's name and its parameters. No variable has this class.
    Spec,
}

impl Place {
    fn takes_terms(self) -> bool {
        !matches!(
            self,
            Place::Dim | Place::Cof | Place::CofInArg | Place::Spec
        )
    }

    fn takes_pretypes(self) -> bool {
        matches!(self, Place::Classifier | Place::Domain)
    }

    fn name(self) -> &'static str {
        match self {
            Place::Dim => "a dimension",
            Place::Cof | Place::CofInArg => "a cofibration",
            Place::Term => "a term",
            Place::Classifier => "a type or a pretype",
            Place::Domain => "the domain of a function type",
            Place::Arg => "an argument",
            Place::Spec => "the line of a `tcoe`, a data sort's name and its parameters,",
        }
    }
}

/// What [`scope_check`] knows of where it stands.
struct Scope<'a, 'v> {
    /// The class of the variable at an index of the context that the walked term stands in.
    /// `None` past that context's end.
    outer: &'a dyn Fn(&Store<'v>, u32) -> Option<Class>,
    /// The classes of the binders entered since the root, outermost first.
    entered: Vec<Class>,
    /// The places in `entered` of those that are no terms, and a bit for each of them among the nearest 64.
    others: Vec<u32>,
    near: u64,
    /// How many of the nearest variables are terms, and the numbers of the root and of the nearest binder ([`Met::binder`]).
    terms: u32,
    root: u32,
    binder: u32,
    /// How many level parameters are in scope.
    nlevels: u32,
}

impl<'a, 'v> Scope<'a, 'v> {
    fn new(
        st: &mut Store<'v>,
        outer: &'a dyn Fn(&Store<'v>, u32) -> Option<Class>,
        nlevels: u32,
    ) -> Self {
        // (to count too few only makes a node go by [`Scope::seen`])
        let terms = (0..64).take_while(|&i| outer(st, i) == Some(Class::Term));
        let (terms, root) = (terms.count(), st.met.binder());
        Scope {
            outer,
            entered: Vec::new(),
            others: Vec::new(),
            near: 0,
            terms: terms as u32,
            root,
            binder: root,
            nlevels,
        }
    }

    fn enter(&mut self, st: &mut Store<'v>, class: Class) {
        let place = self.entered.len() as u32;
        self.others.extend((class != Class::Term).then_some(place));
        self.near = self.near << 1 | u64::from(class != Class::Term);
        self.entered.push(class);
        self.terms = (self.terms + 1) * u32::from(class == Class::Term);
        self.binder = st.met.binder();
    }

    /// What a node sees of this context. Two contexts that give the same have the same class at each index that it may name.
    fn seen(&self, reach: Reach) -> Seen {
        let (depth, mut left) = (self.entered.len() as u32, self.near & reach.named);
        let near = std::iter::from_fn(|| {
            let index = (left != 0).then(|| left.trailing_zeros());
            left &= left.wrapping_sub(1);
            index
        });
        let far = &self.others[..self.others.len() - self.near.count_ones() as usize];
        let named = near.chain(far.iter().rev().map(|at| depth - 1 - at));
        let (mut named, mut word) = (named.take_while(|it| *it < reach.bound), 0);
        for index in named.by_ref().take(4) {
            let class = self.entered[(depth - 1 - index) as usize];
            word = word << 16 | u64::from(index.min(FAR) << 2 | (class as u32 + 1));
        }
        // (the indices rise, so the last is the largest)
        match named.next().is_some() || word >> 2 & u64::from(FAR) == u64::from(FAR) {
            true => Seen::Under(self.binder),
            false => Seen::Others(self.root, depth.min(reach.bound), word),
        }
    }

    /// To hand to [`Scope::leave`].
    fn here(&self) -> (usize, u64, u32, u32) {
        (self.entered.len(), self.near, self.terms, self.binder)
    }

    fn leave(&mut self, (depth, near, terms, binder): (usize, u64, u32, u32)) {
        self.entered.truncate(depth);
        while self.others.pop_if(|at| *at as usize >= depth).is_some() {}
        (self.near, self.terms, self.binder) = (near, terms, binder);
    }
}

/// An index has fourteen bits in [`Seen::Others`], and a class two: `Class::Term`, the last, is never listed.
const FAR: u32 = (1 << 14) - 1;

/// [`Scope::seen`]
enum Seen {
    /// the root, how many of the binders since then are in reach, and the index and class of each of those that is no term and may be named
    Others(u32, u32, u64),
    /// they are too many or too far to list: the number of the nearest binder
    Under(u32),
}

/// The free indices that a term may name.
#[derive(Clone, Copy)]
struct Reach {
    /// All are below this. (`u32::MAX`: no bound is known.)
    bound: u32,
    /// a bit for each of the first 64; those beyond count as named
    named: u64,
}

impl Reach {
    const NONE: Reach = Reach { bound: 0, named: 0 };

    fn of(index: u32) -> Reach {
        let (bound, named) = (index.saturating_add(1), 1u64.checked_shl(index));
        let named = named.unwrap_or(0);
        Reach { bound, named }
    }

    fn max(self, other: Reach) -> Reach {
        let (bound, named) = (self.bound.max(other.bound), self.named | other.named);
        Reach { bound, named }
    }

    /// The same from outside so many binders.
    fn outside(self, binders: usize) -> Reach {
        let by = binders.min(64) as u32;
        let unknown = if self.bound > 64 {
            !u64::MAX.checked_shr(by).unwrap_or(0)
        } else {
            0
        };
        let named = self.named.checked_shr(by).unwrap_or(0) | unknown;
        let bound = match self.bound {
            u32::MAX => u32::MAX,
            bound => bound.saturating_sub(binders as u32),
        };
        Reach { bound, named }
    }
}

/// A context of a declaration, by its size: `all` variables, of which the innermost `dims` are
/// dimensions (a constructor's, in its faces) and the others terms.
#[derive(Clone, Copy)]
pub(crate) struct Vars {
    pub(crate) all: u32,
    pub(crate) dims: u32,
}

/// [`scope_check`] of `t`, at a place for `place`, under `vars` and `nlevels` level parameters: the one pass
/// that an item gets which is admitted on trust (`globals.rs`).
pub(crate) fn scope_ok_at<'v>(
    ev: &Ev<'_, 'v>,
    st: &mut Store<'v>,
    t: TmId,
    place: Place,
    vars: Vars,
    nlevels: u32,
) -> Result<(), Error> {
    let class = |i| {
        if i < vars.dims {
            Class::Dim
        } else {
            Class::Term
        }
    };
    let outer = |_: &Store<'v>, i| (i < vars.all).then(|| class(i));
    let mut sc = Scope::new(st, &outer, nlevels);
    scope_check(ev, st, &mut sc, t, place).map(drop)
}

/// `Err` of [`Error::new`] at `t`, its words formatted here, out of line. [`scope_check`] recurses as
/// deep as the term: built in place, each of its refusals took stack space of its own in every
/// frame of that recursion.
#[cold]
#[inline(never)]
fn refused_at<T>(t: TmId, kind: ErrorKind, words: std::fmt::Arguments<'_>) -> Result<T, Error> {
    Err(Error::new(kind, words.to_string()).at(t))
}

/// The refusal of `t`, which is `what`, at a place for `place`.
#[cold]
#[inline(never)]
fn ill_sorted<T>(t: TmId, what: &str, place: Place) -> Result<T, Error> {
    refused_at(
        t,
        ErrorKind::IllSorted,
        format_args!("{} is wanted here, and this is {what}", place.name()),
    )
}

/// A level occurring in the term `t`: it mentions none but the `nlevels` parameters in scope, and is small
/// ([`Level::is_small`] — which is what keeps level arithmetic away from its bound everywhere else, `level.rs` module doc).
#[inline(never)]
pub(crate) fn level_scoped(t: TmId, l: &Level, nlevels: u32) -> R<()> {
    if !l.params_below(nlevels) {
        refused_at(
            t,
            ErrorKind::LevelScope,
            format_args!(
                "the level `{l}` mentions a parameter the definition does not have (it has {nlevels})"
            ),
        )
    } else if !l.is_small() {
        let why = format_args!("the level `{l}` is too large");
        refused_at(t, ErrorKind::LevelTooLarge, why)
    } else {
        Ok(())
    }
}

/// A level given outside a term (a declared universe): scoped and small.
pub(crate) fn declared_level_ok(ts: &Terms, l: &Level, nlevels: u32) -> R<()> {
    // a throwaway `Type ℓ` node gives the error something to point at
    let t = ts.add(Tm::Type(ts.level(l.clone())));
    level_scoped(t, l, nlevels).or_else(|e| match e.kind {
        ErrorKind::LevelTooLarge => refused_at(
            t,
            e.kind,
            format_args!(
                "a universe level beyond the kernel's bound of {} for written levels",
                Level::INPUT_MAX
            ),
        ),
        _ => Err(e),
    })
}

/// The refusal of `t`, a reference to what is named `name` and takes `want` level arguments, which is given `given`.
#[cold]
#[inline(never)]
fn level_arity<T>(ts: &Terms, t: TmId, name: &str, want: u32, given: usize) -> R<T> {
    let (who, which) = match ts.get(t) {
        Tm::PathCon(..) => (format!("the path constructor `{name}`"), String::new()),
        Tm::Elim(..) => (
            format!("`elim {name}`"),
            format!(
                " (the declaration's {}, then the motive's universe)",
                want - 1
            ),
        ),
        _ => (format!("`{name}`"), String::new()),
    };
    let why = format_args!("{who} takes {want} level argument(s){which} but is given {given}");
    refused_at(t, ErrorKind::LevelArity, why)
}

/// The declaration of the sort `s`, which `t` names: a recorded read.
#[inline(never)]
fn sort_of<'g, 'v>(ev: &Ev<'g, 'v>, st: &mut Store<'v>, t: TmId, s: SortRef) -> R<&'g DataDecl> {
    match ev.has_data(s.data).then(|| ev.data_iface(st, s.data)) {
        Some(decl) if (s.sort as usize) < decl.sorts.len() => Ok(decl),
        Some(decl) => refused_at(
            t,
            ErrorKind::UnknownData,
            format_args!(
                "data declaration `{}` (#{}) has no sort #{}",
                decl.sorts.first().map_or("?", |x| &x.name),
                s.data.0,
                s.sort
            ),
        ),
        None => refused_at(
            t,
            ErrorKind::UnknownData,
            format_args!("data declaration #{} does not exist", s.data.0),
        ),
    }
}

/// The constructor `c`, which `t` names, with its declaration: a recorded read.
#[inline(never)]
fn con_of<'g, 'v>(
    ev: &Ev<'g, 'v>,
    st: &mut Store<'v>,
    t: TmId,
    c: ConRef,
) -> R<(&'g DataDecl, &'g ConDecl)> {
    let decl = ev.has_data(c.data).then(|| ev.data_iface(st, c.data));
    match decl.and_then(|d| Some((d, d.cons.get(c.con as usize)?))) {
        Some(found) => Ok(found),
        None => refused_at(
            t,
            ErrorKind::UnknownData,
            format_args!(
                "data declaration #{} does not exist or has no constructor #{}",
                c.data.0, c.con
            ),
        ),
    }
}

/// `t` is `c t̄` with `given` arguments: the form of a POINT constructor, applied to exactly its fields.
#[inline(never)]
fn point_form(t: TmId, con: &ConDecl, given: usize) -> R<()> {
    if con.path.is_some() {
        refused_at(
            t,
            ErrorKind::ConstructorArity,
            format_args!(
                "`{0}` takes dimensions: it is written as the constant `{0}{{ℓ̄}}` applied to the parameters, its fields and its dimensions",
                con.name
            ),
        )
    } else if given != con.fields.len() {
        let (name, fields) = (&con.name, con.fields.len());
        let why = format_args!("`{name}` takes {fields} field(s) but is given {given}");
        refused_at(t, ErrorKind::ConstructorArity, why)
    } else {
        Ok(())
    }
}

/// `t` is `c{ℓ̄}`: the form of a constructor with dimensions.
#[inline(never)]
fn path_form(t: TmId, con: &ConDecl) -> R<&PathCon> {
    match &con.path {
        Some(path) => Ok(path),
        None => refused_at(
            t,
