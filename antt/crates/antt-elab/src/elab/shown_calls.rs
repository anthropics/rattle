// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A stuck eliminator is DISPLAYED as the call of the function that it was compiled from.
//!
//! An application of an eliminator is matched, on terms, against the eliminators of the functions that have one of two shapes ([`Shape`]). The
//! answer is an [`antt_text::copy::ShownCall`], which only the copier can read, and only into a text. NOTHING IS BUILT: no node is added to the term
//! arena, no term is stored, and no term comes back. (Six exceptions. What is chosen for a binder which nothing tells gets a
//! node, since it is no part of the application: [`Index::fill`]. Whoever makes the `ShownCall` renumbers an argument that was found beneath binders, so that the copier
//! gets it as a term of the place: `Seen::shown_call`. The constructors of a call at constructors are built: [`Index::read`]. So is the type of an argument whose place does not fix it: [`Asking::type_of`]. And so are a function of a variable's fields, [`Asking::abstracted_over`], and a path that is written out, [`Asking::by_its_faces`]. None of it is stored.)
//!
//! The match finds something for each of the function's binders on which its eliminator hangs ([`Solution`]) and a level for each level parameter,
//! such that the call unfolds to the application by δ, β and ζ alone (and η, for a call that is short of its last arguments; by `the A t` being `t` at a tuple pattern; and, for a function whose body
//! only computes to its eliminator, by `the A t` being `t`, by a component of a record value and by an eliminator at a constructor with no field: [`Computed`]). A binder for which it finds
//! nothing is shown as a term of the binder's type, if one is at hand ([`Index::fill`]), and else as `_`: whatever stands there, the call
//! unfolds so. A level that it does not determine, or a form that it does not know, leaves the application as it is.
//!
//! Where that names nothing, the display has two more tries: the eliminators inside the functions' cases, and the components of a memo ([`Inside`], [`splits_of`]); then the first match again, with
//! fields for variables ([`Asking::fields`]).

use antt_terms::Globals;
use antt_terms::globals::DefBody;
use antt_terms::level::{Level, LevelParam};
use antt_terms::published::Items;
use antt_terms::syntax::{ConRef, DefId, Ix, LevelArgs, Name, SortRef, Terms, Tm, TmId};

use crate::hash::Map;
use antt_text::names::{lifted_out, numbered_by_antt};
use antt_text::readback::{ArgumentFrom, ByCases, EliminatorOf};

/// An eliminator in a definition's body: the body of the λ that is its motive for the sort eliminated, and a digest of that sort's number and the nodes of its own arguments. (A body can have one node for many motives.)
pub(crate) type Eliminator = (TmId, u64);

pub(crate) fn eliminator(motive: TmId, sort: u32, own: impl Iterator<Item = TmId>) -> Eliminator {
    use std::hash::{Hash, Hasher};
    let mut digest = antt_terms::store::FixedHasher::default();
    sort.hash(&mut digest);
    own.for_each(|it| it.hash(&mut digest));
    (motive, digest.finish())
}

/// How many pairs of nodes one question may compare. Printing counts no step, so the work is bounded here.
const PAIRS: u32 = 20_000;

/// [`PAIRS`] for the question which call an application is. A function by clauses over a type that is built on `Mu` takes some 7,000 for each variant, and to print its eliminator costs far more.
const PAIRS_FOR_A_CALL: u32 = 20 * PAIRS;

/// How many nodes a term may have, for another to be built of it ([`Asking::type_of`], [`Asking::abstracted_over`]).
const TYPED: usize = 1_000;

/// How deep one question may go into the two terms.
const DEPTH: u32 = 256;

/// How many steps the body of one definition may take to come to its eliminator, when it is entered in the index ([`head_form`]).
const STEPS: u32 = 2_000;

/// A function that is compiled to `λ p̄. let f.@elim = elim D ℓ̄ ps P m̄ in λ r̄. f.@elim ā` (one by cases), or to `λ x̄. elim D ℓ̄ ps P m̄ ā` (one whose body is
/// a written `elim`; a typed one of `x̄` has its annotation under it, [`Shape::kept`]), where `ā` are some of the binders, of `p̄` or of `r̄`. Of the first shape there is a second form, `… in λ r̄. (f.@elim ā₁).k ā₂`: a function of a
/// `mutual` block in which several match on one type, which is a component of the one elimination (matches §11.9). In the first shape the eliminator
/// may stand wrapped, `let f.@elim = Y.rec_below ps P (elim D ℓ̄ ps P' m̄) in …`: a function with a call two constructors down ([`Memo`]).
///
/// Or a function `λ x̄. b` whose body `b` only COMPUTES to `elim D ℓ̄ ps P m̄ ā` ([`Computed`]).
struct Shape {
    /// the definition whose name is shown: the function itself, or the sealed constant that equals it where it unfolds
    shown: DefId,
    /// its whole name
    name: Option<std::sync::Arc<str>>,
    /// the definition whose body has the shape
    holder: DefId,
    level_params: u32,
    /// how many binders the function has: the arguments of a call
    binders: usize,
    /// how many of them, the first, `ps P m̄` stand beneath
    over: usize,
    /// What else `ps P m̄` stand beneath: the annotation of a typed binder, `λ (x : A).`, is kept as `let _ : A = x in` under its λ (spec §4.4). The place of each
    /// such `let` among all that they stand beneath, counted from the outermost, in order. Nothing mentions one.
    kept: Vec<usize>,
    levels: LevelArgs,
    /// `ps P m̄`
    own: Vec<TmId>,
    /// `ā`
    then: Vec<Then>,
    /// which of the binders the eliminator is applied to as what it eliminates
    matched: usize,
    /// where the function is a component of the elimination: which, and after how many of `ā` it is taken
    component: Option<Component>,
    /// where each of `P m̄` is a reference to a numbered definition that antt made: those definitions ([`Index::families`])
    family: Option<Box<[DefId]>>,
    /// where the eliminator stands wrapped
    memo: Option<Memo>,
    /// where the body only computes to the eliminator
    computed: Option<Computed>,
    /// where the eliminator stands inside a case of the function's own
    inside: Option<Inside>,
    /// [`cases_that_are_a_path`]
    paths: Vec<(usize, TmId)>,
}

/// A component that is taken of an application, and after how many arguments.
type Component = (Name, usize);

impl Shape {
    /// Where a match of the eliminator and its own arguments begins.
    fn way(&self) -> Way {
        let way = self.computed.as_ref().map_or_else(Way::default, |c| Way {
            binds: c.binds.clone(),
            frames: c.frames.clone(),
            at: c.at,
            steps: true,
            ..Way::default()
        });
        match &self.inside {
            Some(inside) => Way {
                split: inside.split.clone(),
                hypotheses: inside.hypotheses.clone(),
                ..way
            },
            None => way,
        }
    }

    /// How many things the match looks for: the function's binders and, after them, the fields of the constructors that were matched on the way ([`Inside`]).
    fn variables(&self) -> usize {
        (self.inside.as_ref()).map_or(self.binders, |inside| inside.split.len())
    }
}

/// Of an eliminator that stands inside a case of a function's own, as that of a nested pattern or of a second argument does. The function's call at constructors, `f (suc n) m`, computes to it
/// ([`splits_of`]). The VARIABLES of such a call are the function's binders and then the fields of those constructors, numbered in the order in which they are met.
struct Inside {
    /// [`Way::split`] and [`Way::hypotheses`], as the steps left them
    split: Vec<Option<Split>>,
    hypotheses: Vec<Hypothesis>,
    /// how many indices the eliminated sort has
    indices: usize,
}

/// What stands for a variable that was matched on the way to an eliminator: the constructor, at the variables that are its fields.
#[derive(Clone)]
struct Split {
    con: ConRef,
    fields: std::ops::Range<usize>,
}

/// What a case is handed for a recursive field: the eliminator of the field's sort, with the levels and the own arguments of the eliminator whose case it is, applied to the field.
#[derive(Clone)]
struct Hypothesis {
    sort: SortRef,
    levels: LevelArgs,
    /// where the levels stand
    at: Scope,
    own: std::sync::Arc<[Part]>,
    /// how many indices the field's sort has
    indices: usize,
    field: Pending,
}

/// One of the arguments that a function's eliminator is applied to after its own.
#[derive(Clone, Copy)]
enum Then {
    /// One of the function's binders, first to last, where it stands there for the first time. What the application has there stands for the binder.
    Binder(usize),
    /// The course-of-values memo, `Y.below ps P F ī x`, of a data type with `params` parameters. The application must have it there, at the same `F ī x`, folded or
    /// unfolded ([`Asking::is_its_memo`]).
    Memo { memo: Part, params: usize },
    /// Anything else: a binder that has stood there before (an index that the function takes as an argument too), `Prim.refl` for an index equation. The
    /// application must have the same there.
    Is(Part),
    /// One of the function's binders that has stood there before, by its number: of the first shape, where `ā` stands beneath more binders than the eliminator's own arguments do, so that a
    /// variable of `ā` is no part of the pattern. The application must have there what stands for the binder.
    Again(usize),
    /// Something that [`splits_of`] handed on, a hypothesis or a variable that was met before: the application must have that same thing at this place.
    Handed(Bind),
}

impl Then {
    fn binder(self) -> Option<usize> {
        match self {
            Then::Binder(k) => Some(k),
            Then::Memo { .. } | Then::Is(_) | Then::Again(_) | Then::Handed(_) => None,
        }
    }
}

/// Of a function `λ x̄. b` whose body is no eliminator applied, but comes to one, `elim D ℓ̄ ps P m̄ ā`, stuck on one of `x̄`, by the steps of [`head_form`]. So do
/// the terms that matches are compiled to after the literature (the matches specification, 9.9, 11.6, 11.7, 11.9.6):
/// - at an indexed family, `elim D ℓ̄ ps P m̄ ē y Σ refl̄ Δ₂`: no step, but an index may stand in `Σ` again, and each index equation has its `Prim.refl`;
/// - with a call two constructors down, `Y.rec_below ps P (λ ȳ y' H Σ° q̄ Δ₂. rest) ē y Σ refl̄ Δ₂`, where `rest` splits `y'` and hands `H` on. At an indexed
///   family `rest` first takes the equations by `Id`'s eliminator, which meets the call's `refl`;
/// - in a `mutual` block, `(f.@k ps ē y).j Σ refl̄ Δ₂`. The numbered definition `f.@k`, which the block's functions share, is such a `Y.rec_below` whose step gives
///   a tuple, or `λ ps ȳ y'. elim D ℓ̄ ps P̄ m̄ ȳ y'` over a `mutual` signature;
/// - a written `elim y [ … ]` with no motive, `let x : Y = y in elim D ℓ̄ ps P m̄ x` (12.3).
///
/// No term is built for what the body comes to. It is a part of some body, with an ENVIRONMENT that says what stands for the binders that the steps have
/// passed ([`Way::binds`]). The steps are conversions at every `x̄`. So a call unfolds to the application if the application is that part under the environment
/// and under what is found for `x̄`, which is what the match asks.
struct Computed {
    /// [`Way::binds`] and [`Way::frames`], as the steps left them
    binds: Vec<(Bind, u32)>,
    frames: Vec<Vec<Level>>,
    /// where the eliminator and its own arguments stand
    at: Scope,
    /// the definitions that the steps looked through, whose bodies a shown call rests on
    through: Vec<DefId>,
}

/// Of a function that goes through its type's course-of-values memo (matches §11.7, s6 §6.7). `Y.rec_below ps P F ī x` is `F ī x (Y.below ps P F ī x)`, so the
/// function's stuck call is its eliminator `F` applied to `ī x`, and then to ONE MORE argument, the memo, before what else it takes. The
/// application is that call only if the memo is `Y.below`'s own eliminator, at the same `F`, applied to the same `ī x`.
///
/// `Y.below`'s `ps` and `P` are not held against the wrapper's. Typing leaves them no room: `x`'s type fixes `ps`, and the memo's cases hold `F y b` at
/// each recursive field `y`, which must have the type `P y`. Where no field reaches, `P` stands only in the memo's type, which is the domain
/// that `F ī x` expects: both are stuck on `x`, so conversion has compared them part by part.
struct Memo {
    /// `Y.rec_below` and `Y.below`, whose bodies a shown call rests on
    wrapper: DefId,
    below: DefId,
    /// the sort `Y`
    sort: SortRef,
    /// how many arguments `ī x` has
    after: usize,
    /// `Y.below` is `λ ps P F. elim D ℓ̄ ps P'' m̄''`: its level parameters, how many binders it has, and that eliminator's levels and arguments
    level_params: u32,
    binders: usize,
    levels: LevelArgs,
    own: Vec<TmId>,
}

/// The functions of that shape that a session holds, by the sort that they eliminate, in the order of their whole names. (Not of their ids,
/// which go by the order in which the session took the modules in.)
///
/// It belongs to ONE session, whose table holds it ([`super::Table`]), and is brought up to date before each question
/// ([`Index::extend`]). That is sound because of what the kernel promises of a session's definitions (`Globals::end_group`,
/// `Globals::abandon_prepared`): a row is appended once, with its definition or empty; a definition is never replaced; one that is withdrawn
/// leaves its row empty, and its id is spent. So each row is read once. A function that has been withdrawn since is still listed, and
/// whoever asks turns it down, since the session no longer holds it.
#[derive(Default)]
pub(crate) struct Index {
    /// how many rows of the session's definitions have been read
    read: usize,
    by_sort: Map<SortRef, Vec<Shape>>,
    /// the eliminators inside the cases of those functions ([`Inside`]), likewise
    inside: Map<SortRef, Vec<Shape>>,
    /// The functions whose body comes to `Y.rec_below ps P F ī x ā`, by `Y.below`, likewise. The own arguments of such a shape are `ps P F` ([`Asking::at_a_field`]).
    at_a_memo: Map<DefId, Vec<Shape>>,
    /// The functions whose eliminator antt has admitted as a definition of its own (matches §9.8a), by that definition, likewise. The own arguments of such a shape are those that the
    /// definition's λs take.
    called: Map<DefId, Vec<Shape>>,
    /// such a shape with that definition, by the holder of the function's body, until the function is entered
    to_be_called: Map<DefId, (DefId, Shape)>,
    /// the definitions of the shape that antt made to hold a body, each until the sealed constant that equals it is admitted
    waiting: Map<DefId, (SortRef, Shape)>,
    /// The definitions that have been given their bodies since the last look, each with the sealed constant whose body it holds.
    pub(crate) came: Vec<(DefId, DefId)>,
    /// The definitions that are not read in the order of their ids: what a hand has admitted, and what it was promised for ([`Index::installed`]).
    apart: crate::hash::Set<DefId>,
    /// those that are still to be read, in their order, after so many rows
    late: Vec<(usize, Vec<DefId>)>,
    /// Once modules are walked side by side: how many rows there were then. What comes later is told ([`Index::is_told`]).
    upto: Option<usize>,
    /// those that were read with their bodies withheld
    without_bodies: crate::hash::Set<DefId>,
    /// The functions of a `mutual` block name ONE definition for each motive and case (`antt_matches::sem::Sem::shared`), which antt
    /// makes for that block and nothing else can name. By those definitions: the definitions that hold the bodies of the block's functions.
    /// One function's unfolding brings the others' eliminators into a term: `even (suc n)` computes to what `odd n` unfolds to.
    families: Map<Box<[DefId]>, Vec<DefId>>,
    /// The eliminators in the bodies of the functions of `by_sort` ([`clauses_of`], [`proposed_for`]), each with the definition that holds the body.
    clauses: Map<Eliminator, Vec<(EliminatorOf, DefId)>>,
    /// those of [`splits_of`], likewise: asked for an eliminator of which `clauses` knows nothing
    typed_clauses: Map<Eliminator, Vec<(EliminatorOf, DefId)>>,
    /// those of `waiting`'s kind that have no shape ([`Function::with_no_shape`])
    waiting_too: Map<DefId, Function>,
    /// the definitions that a pattern is looked through ([`is_looked_through`]), each with its body
    looked: Map<DefId, TmId>,
    /// the definitions that are short for a constructor, `λ x̄. c ā`, as a `pattern abbrev` is, each with its body ([`Way::opened`])
    short_for: Map<DefId, TmId>,
    /// Each function whose body only computes to its eliminator ([`Computed`]), keyed both by the definition that holds its body and by the one that is shown: how it computes
    /// to it, and the definition that holds the body, which the answer goes by.
    kinds: Map<DefId, (ByCases, DefId)>,
    /// the data types' `rec_below` and `below` ([`Memo::wrapped_by`])
    memos: crate::hash::Set<DefId>,
    /// of those, each `rec_below`, with how many binders `q̄ F` it has: the step is the last of them
    wrappers: Map<DefId, usize>,
    /// Of each step `λ ȳ y' H. …` that a definition's body hands to a `rec_below` where a match can stand ([`steps_in`]): what stands beneath its first λ. (No two definitions
    /// share such a node, so it is that definition's own.)
    steps: crate::hash::Set<TmId>,
    /// The steps that are definitions of their own, `Y.rec_below ps P (f.k p̄)`, and the definitions that hold such a step's first split at an indexed family (matches §9.8a).
    named_steps: crate::hash::Set<DefId>,
    /// the definitions with the body and the level of the prelude's `Path`
    pub(crate) paths: Vec<DefId>,
}

/// What [`calls_told`] has found. Few functions are ever asked about, and to enter one costs far more than to list its motives. So it lists every definition's
/// motives, and enters a function when it is asked about one of them.
#[derive(Default)]
struct ToBuild {
    /// how many definitions have been gone over
    read: usize,
    /// Those of them that the asker did not see, which another thread may have had in hand, each with its number among all that were put off.
    unseen: Vec<(u32, usize)>,
    put_off: u32,
    /// the eliminators of which nothing was known, each with `put_off` as it was then
    asked: Map<(TmId, Option<u64>), u32>,
    /// the definitions that have not been entered, by the body of each motive at their head or in a case
    waiting: Map<TmId, Vec<DefId>>,
    entered: crate::hash::Set<DefId>,
    /// as [`Index::clauses`]; `None` too where the call would hold more
    clauses: Map<Eliminator, Option<EliminatorOf>>,
    /// the eliminators that have been listed, by their motives
    listed: Map<TmId, Vec<u64>>,
}

#[cfg(test)]
thread_local! {
    /// (test hook) What [`calls_told`] makes of each answer, in a session that this thread opens.
    pub(crate) static LIE: std::cell::Cell<fn(Items<'_>, EliminatorOf) -> EliminatorOf> = const { std::cell::Cell::new(|_, it| it) };
}

/// What a session carries for its read-back. It lists no read. A value that holds a function's eliminator has come of that function's body, and the kernel has listed the function, by its
/// name, and the data type that it takes apart.
pub(crate) fn calls_told() -> antt_text::readback::CallsTold {
    let found = std::sync::Mutex::new(ToBuild::default());
    #[cfg(test)]
    let lie = LIE.get();
    antt_text::readback::CallsTold(Box::new(move |ts, items, motive| {
        // (No admitted body holds such a node. And two threads can give one scratch id to two terms, so none may be a key here.)
        if motive.0.is_scratch() {
            return None;
        }
        let mut found = (found.lock()).unwrap_or_else(std::sync::PoisonError::into_inner);
        let told = found.clause(ts, items, motive).cloned();
        #[cfg(test)]
        let told = told.map(|it| lie(items, it));
        told
    }))
}

impl ToBuild {
    /// Which call the eliminator is ([`Index::clauses`]), for a term that is built, and not shown: only where [`EliminatorOf::holds_no_more`], and not of a definition that antt made: one that holds
    /// an abstract function's body, whose call does not unfold everywhere, a `where` function or a numbered one.
    #[expect(
        clippy::disallowed_methods,
        reason = "it looks at every definition of the session, and an answer goes by a body that the kernel has listed as read"
    )]
    fn clause(
        &mut self,
        ts: &Terms,
        items: Items<'_>,
        (motive, own): (TmId, Option<u64>),
    ) -> Option<&EliminatorOf> {
        let (defs, nodes) = (items.defs(), ts.final_lengths()[0]);
        let seen = |id| (defs.get(id)).is_some_and(|def| def.block.end as usize <= nodes);
        let new = std::mem::replace(&mut self.read, defs.len())..self.read;
        let (new, unseen): (Vec<_>, Vec<_>) = new.partition(|id| seen(*id));
        for id in unseen {
            self.put_off += 1;
            self.unseen.push((self.put_off, id));
        }
        self.list(ts, items, new);
        let waited = self.enter(ts, items, motive);
        // (whoever holds the eliminator of a function that may be entered sees the function)
        let mut its = own.iter().chain(
            self.listed
                .get(&motive)
                .filter(|_| own.is_none())
                .into_iter()
                .flatten(),
        );
        if !its.any(|own| self.clauses.contains_key(&(motive, *own))) && (own.is_some() || !waited)
        {
            let since = self.asked.insert((motive, own), self.put_off).unwrap_or(0);
            let from = self.unseen.partition_point(|it| it.0 <= since);
            let came = self.unseen.extract_if(from.., |it| seen(it.1));
            let came = came.map(|it| it.1).collect();
            self.list(ts, items, came);
            self.enter(ts, items, motive);
        }
        let own = match (own, &self.listed.get(&motive)?[..]) {
            (Some(own), _) | (None, &[own]) => own,
            _ => return None,
        };
        self.clauses.get(&(motive, own))?.as_ref()
    }

    /// The definitions that wait under the motive; whether there were any.
    #[expect(
        clippy::disallowed_fields,
        reason = "as for `ToBuild::clause`, whose helper it is"
    )]
    fn enter(&mut self, ts: &Terms, items: Items<'_>, motive: TmId) -> bool {
        let (globals, waiting) = (&(ts, items), self.waiting.remove(&motive));
        for &d in waiting.iter().flatten() {
            if let Some(def) = globals.def(d).filter(|_| self.entered.insert(d))
                && let DefBody::Checked(body) = def.body
                && let Some((sort, shape)) = of_the_two_shapes(globals, d, def.level_params, body)
                && !lifted_out(&def.name)
                && !is_numbered(globals, d)
            {
                for (motive, clause) in clauses_of(globals, sort, &shape) {
                    (self.clauses.entry(motive))
                        .and_modify(|two| *two = None)
                        .or_insert(clause.holds_no_more.then_some(clause));
                }
            }
        }
        waiting.is_some()
    }

    #[expect(
        clippy::disallowed_methods,
        clippy::disallowed_fields,
        reason = "as for `ToBuild::clause`, whose helper it is"
    )]
    fn list(&mut self, ts: &Terms, items: Items<'_>, ids: Vec<usize>) {
        let (globals, it, mut todo) = (&(ts, items), self, Vec::new());
        for id in ids {
            if let Some(DefBody::Checked(body)) = items.defs().get(id).map(|def| def.body) {
                todo.push(body);
            }
            while let Some(t) = todo.pop() {
                let mut head = t;
                while let Tm::App(f, _) = ts.get(head) {
                    head = f;
                }
                match ts.get(head) {
                    Tm::Lam(_, under) => todo.push(under),
                    Tm::Let(_, _, value, under) => todo.extend([value, under]),
                    Tm::Elim(sort, _) if let Some(data) = globals.data(sort.data) => {
                        let (mut own, motives) = (spine(ts, t).1, data.nparams());
                        own.truncate(data.elim_shared());
                        let (d, mut new) = (DefId(id as u32), false);
                        for (&motive, k) in own.iter().skip(motives).zip(0..data.nsorts() as u32) {
                            let Tm::Lam(_, motive) = ts.get(motive) else {
                                continue;
                            };
                            let this = eliminator(motive, k, own.iter().copied()).1;
                            let listed = it.listed.entry(motive).or_default();
                            let holders = it.waiting.entry(motive).or_default();
                            // (met before: cases can share a node)
                            if holders.last() != Some(&d) || !listed.contains(&this) {
                                new |= k == sort.sort;
                                holders.push(d);
                                listed.extend((!listed.contains(&this)).then_some(this));
                            }
                        }
                        todo.extend(own.iter().skip(motives + data.nsorts()).filter(|_| new));
                    }
                    _ => {}
                }
            }
        }
    }
}

/// What the readers of a function's shape read: a session, or a task's view of one.
trait Source {
    fn terms(&self) -> &Terms;
    fn def(&self, d: DefId) -> Option<&antt_terms::globals::Def>;
    fn data(&self, x: antt_terms::syntax::DataId) -> Option<&antt_terms::data::DataDecl>;
}

#[expect(
    clippy::disallowed_methods,
    reason = "as for `Index::extend`, whose helpers read through it"
)]
impl Source for Globals {
    fn terms(&self) -> &Terms {
        self.terms()
    }
    fn def(&self, d: DefId) -> Option<&antt_terms::globals::Def> {
        self.def(d)
    }
    fn data(&self, x: antt_terms::syntax::DataId) -> Option<&antt_terms::data::DataDecl> {
        self.data(x)
    }
}

impl Source for (&Terms, Items<'_>) {
    fn terms(&self) -> &Terms {
        self.0
    }
    fn def(&self, d: DefId) -> Option<&antt_terms::globals::Def> {
        self.1.def(d)
    }
    fn data(&self, x: antt_terms::syntax::DataId) -> Option<&antt_terms::data::DataDecl> {
        self.1.data(x)
    }
}

impl std::fmt::Debug for Index {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "the functions by cases among {} definition(s)",
            self.read
        )
    }
}

#[cfg(test)]
impl Index {
    /// What it lists, but for the terms.
    pub(crate) fn census(&self) -> String {
        let of = |all: &Vec<Shape>| Vec::from_iter(all.iter().map(|s| (s.shown, s.holder)));
        let by_sort = |all: &Map<SortRef, Vec<Shape>>| {
            let first = |x| SortRef {
                data: antt_terms::syntax::DataId(x),
                sort: 0,
            };
            Vec::from_iter((0..99).map(|x| all.get(&first(x)).map(of)))
        };
        let by_def = |all: &Map<DefId, Vec<Shape>>| {
            Vec::from_iter(all.sorted().map(|(d, all)| (*d, of(all))))
        };
        let told = |all: &Map<Eliminator, Vec<(EliminatorOf, DefId)>>| {
            Vec::from_iter(all.sorted().map(|(t, all)| (t.0, all.len(), all[0].1)))
        };
        format!(
            "{:?}",
            (
                (by_sort(&self.by_sort), by_sort(&self.inside)),
                (by_def(&self.at_a_memo), by_def(&self.called)),
                (told(&self.clauses), told(&self.typed_clauses)),
                (self.kinds.sorted().map(|(d, it)| (*d, it.1))).collect::<Vec<_>>(),
                (self.looked.sorted(), self.short_for.sorted()),
                (self.steps.sorted(), self.named_steps.sorted()),
                (self.waiting.len(), self.waiting_too.len()),
            )
        )
    }
}

/// Which of a function's binders the variable `i` is, seen from beneath `over` of them and the `let`s at the places `kept` ([`Shape::kept`]).
fn binder_at(over: usize, kept: &[usize], i: usize) -> Option<usize> {
    let place = (over + kept.len()).checked_sub(1 + i)?;
    match kept.binary_search(&place) {
        Ok(_) => None,
        Err(lets_before) => Some(place - lets_before),
    }
}

/// The place of the binder `k` among the binders and the `let`s at the places `kept`, counted from the outermost: [`binder_at`]'s inverse.
fn place_of(kept: &[usize], k: usize) -> usize {
    kept.iter()
        .fold(k, |place, l| place + usize::from(*l <= place))
}

fn spine(ts: &Terms, mut t: TmId) -> (TmId, Vec<TmId>) {
    let mut args = Vec::new();
    while let Tm::App(f, u) = ts.get(t) {
        args.push(u);
        t = f;
    }
    args.reverse();
    (t, args)
}

/// [`spine`] of `h ā₁ ā₂`, and of `(h ā₁).k ā₂` too: `h`, all of `ā₁ ā₂`, and in the second form `k` and the length of `ā₁`.
fn spine_through_a_component(ts: &Terms, t: TmId) -> (TmId, Vec<TmId>, Option<(Name, usize)>) {
    let (head, after) = spine(ts, t);
    match ts.get(head) {
        Tm::Proj(of, component) => {
            let (head, mut args) = spine(ts, of);
            let before = args.len();
            args.extend(after);
            (head, args, Some((component, before)))
        }
        _ => (head, after, None),
    }
}

/// Of `rest`, the body of a `let`: if it is `λ r̄. x ā` or `λ r̄. (x ā₁).k ā₂`, with `x` the variable of the `let`: how many `r̄` are, and what stands beneath them. There the variable is read as
/// the `let`'s value, as the evaluator reads it: `let f.@elim = elim … in λ r̄. f.@elim ā`.
fn applies_its_let(ts: &Terms, mut rest: TmId) -> Option<(usize, TmId)> {
    let mut later = 0;
    while let Tm::Lam(_, b) = ts.get(rest) {
        (rest, later) = (b, later + 1);
    }
    let head = spine_through_a_component(ts, rest).0;
    (ts.get(head) == Tm::Var(Ix(later as u32))).then_some((later, rest))
}

/// Of `t`, which is `h ā` or `(h ā₁).k ā₂` with `all` arguments: `h` applied to the first `n` of them, which is a part of `t`.
fn applied_to_the_first(ts: &Terms, mut t: TmId, all: usize, n: usize) -> TmId {
    let mut more = all - n;
    while more > 0 {
        match ts.get(t) {
            Tm::App(f, _) => (t, more) = (f, more - 1),
            Tm::Proj(of, _) => t = of,
            _ => unreachable!("the spine has that many arguments"),
        }
    }
    t
}

/// Whether `t` is an eliminator applied, or a component of one applied, itself applied or not: what [`Index::read`] knows.
pub(crate) fn is_an_elimination(ts: &Terms, t: TmId) -> bool {
    let (head, args, _) = spine_through_a_component(ts, t);
    !args.is_empty() && matches!(ts.get(head), Tm::Elim(..))
}

/// Whether [`Index::read`] can have an answer for `t` at its last try: an elimination, or a component of anything, applied or not.
pub(crate) fn may_be_a_call(ts: &Terms, t: TmId) -> bool {
    is_an_elimination(ts, t) || matches!(ts.get(spine(ts, t).0), Tm::Proj(..))
}

impl Index {
    #[expect(
        clippy::disallowed_methods,
        reason = "as for `extend`, whose helper it is"
    )]
    fn enter(&mut self, globals: &Globals, sort: SortRef, shape: Shape) {
        let name = |d: DefId| globals.def(d).map(|def| def.name.clone());
        if let Some((d, called)) = self.to_be_called.remove(&shape.holder) {
            let (shown, family) = (shape.shown, shape.family.clone());
            let shapes = self.called.entry(d).or_default();
            let at = shapes.partition_point(|s| s.name < name(shown));
            let called = Shape {
                shown,
                name: name(shown),
                family,
                ..called
            };
            shapes.insert(at, called);
        }
        // (a body that passes no definition shows its eliminator as it stands)
        if let Some(computed) = (shape.computed.as_ref()).filter(|c| !c.through.is_empty()) {
            // (Not by whether the eliminator is applied to the memo. A step that first matches on another argument, `λ y H b. elim b [ … H … ]`, only mentions it in its cases.)
            let kind = match (computed.through.iter()).any(|d| self.wrappers.contains_key(d)) {
                true => ByCases::ThroughAMemo,
                false => ByCases::Plainly,
            };
            for d in [shape.holder, shape.shown] {
                self.kinds.insert(d, (kind, shape.holder));
            }
        }
        if let Some(family) = &shape.family {
            let holders = self.families.entry(family.clone()).or_default();
            holders.push(shape.holder);
        }
        // (a call is proposed only for an eliminator of which the argument from the body tells nothing)
        // (A definition that antt numbered has no name to be shown by. Its eliminators are those of the function that calls it.)
        let (argued, mut proposed) = match is_numbered(globals, shape.holder) {
            true => (Vec::new(), Vec::new()),
            false => (
                clauses_of(globals, sort, &shape),
                proposed_for(globals, &self.wrappers, &shape),
            ),
        };
        proposed.retain(|(motive, _)| !argued.iter().any(|(other, _)| other == motive));
        for (motive, clause) in argued.into_iter().chain(proposed) {
            (self.clauses.entry(motive).or_default()).push((clause, shape.holder));
        }
        if !is_numbered(globals, shape.holder) {
            self.enter_the_splits(globals, &Function::of(&shape));
        }
        let shapes = self.by_sort.entry(sort).or_default();
        let own = name(shape.shown);
        let at = shapes.partition_point(|s| s.name < own);
        let paths = cases_that_are_a_path(globals, sort, &shape);
        let name = own;
        shapes.insert(
            at,
            Shape {
                name,
                paths,
                ..shape
            },
        );
    }

    #[expect(
        clippy::disallowed_methods,
        reason = "as for `extend`, whose helper it is"
    )]
    fn enter_the_splits(&mut self, globals: &Globals, function: &Function) {
        let memos = (&self.memos, &self.wrappers);
        let splits = splits_of(globals, &self.looked, memos, function);
        for (motive, clause) in splits.clauses {
            (self.typed_clauses.entry(motive).or_default()).push((clause, function.holder));
        }
        let own = globals.def(function.shown).map(|def| def.name.clone());
        let enter = |shapes: &mut Vec<Shape>, shape: Shape| {
            let (at, name) = (shapes.partition_point(|s| s.name <= own), own.clone());
            shapes.insert(at, Shape { name, ..shape });
        };
        for (sort, shape) in splits.shapes {
            enter(self.inside.entry(sort).or_default(), shape);
        }
        if let Some((below, shape)) = splits.at_a_memo {
            enter(self.at_a_memo.entry(below).or_default(), shape);
        }
    }

    /// What a hand admitted, `tail`, has been installed with what it was admitted for, `promised`; the kernel's table of definitions has `rows` rows.
    pub(crate) fn installed(&mut self, rows: usize, tail: &[DefId], promised: &[DefId]) {
        let new = |d: &&DefId| !promised.contains(d) && self.apart.insert(**d);
        let late = tail.iter().filter(new).chain(promised).copied().collect();
        for d in promised {
            self.apart.insert(*d);
            // (the hand may have read a body that it then withdrew)
            self.waiting.remove(d);
            self.waiting_too.remove(d);
            self.to_be_called.remove(d);
        }
        self.late.push((rows, late));
    }

    pub(crate) fn goes_by_what_it_is_told(&mut self, rows: usize) {
        self.upto.get_or_insert(rows);
    }

    /// These have settled, in this order.
    pub(crate) fn is_told(&mut self, settled: impl Iterator<Item = DefId>) {
        let new = Vec::from_iter(settled.filter(|d| !self.apart.contains(d)));
        self.late.push((0, new));
    }

    pub(crate) fn sets_apart(&mut self, promised: &[DefId]) {
        self.apart.extend(promised.iter().copied());
    }

    pub(crate) fn is_behind(&self, globals: &Globals) -> bool {
        #[expect(clippy::disallowed_methods, reason = "a count")]
        let rows = globals.defs().len();
        self.read < self.upto.unwrap_or(rows) || !self.came.is_empty() || !self.late.is_empty()
    }

    /// Reads the rows that the session's definitions have got since the last call, and of `tail`, what a hand has admitted, those that are new.
    #[expect(
        clippy::disallowed_methods,
        clippy::disallowed_fields,
        reason = "the index looks at every definition of the session. What it finds counts as read by a group only where an answer goes by it, and those definitions `Seen::shown_call` lists"
    )]
    pub(crate) fn extend(&mut self, globals: &Globals, tail: impl Iterator<Item = DefId>) {
        let ts = globals.terms();
        // (a body that has come since its row was read: the row again, and then that of the constant that it is the body of)
        let again: Vec<DefId> = (std::mem::take(&mut self.came).into_iter())
            .filter(|(holder, _)| self.without_bodies.remove(holder))
            .flat_map(|(holder, sealed)| [holder, sealed])
            .collect();
        let tail: Vec<DefId> = tail.filter(|d| self.apart.insert(*d)).collect();
        let mut order = Vec::new();
        let all = self.upto.unwrap_or(globals.defs().len());
        let first = self.upto.map(|rows| (rows, Vec::new()));
        let late = std::mem::take(&mut self.late);
        for (rows, late) in first.into_iter().chain(late).chain([(all, Vec::new())]) {
            let rows = rows.min(all);
            let new = (self.read..rows).map(|id| DefId(id as u32));
            order.extend(new.filter(|d| !self.apart.contains(d)).chain(late));
            self.read = self.read.max(rows);
        }
        for holder in order.into_iter().chain(again).chain(tail) {
            let def = globals.def(holder);
            // (a sealed constant comes after the definition that it equals where it unfolds)
            if let Some(def) = def
                && def.body == DefBody::Sealed
                && let Tm::SubTy(_, _, u) = ts.get(def.ty)
                && let (head, given) = spine(ts, u)
                && let Tm::Def(its, _) = ts.get(head)
                // (Not where the proof that the body takes first is the constant's own argument, `f : [ φ ] → A`: a shape does not count it.)
                && !(given.is_empty() && (globals.def(its).and_then(|d| d.body.held())).is_some_and(|body| matches!(ts.get(body), Tm::LamP(..))))
            {
                let shown = holder;
                if let Some((sort, shape)) = self.waiting.remove(&its) {
                    self.enter(globals, sort, Shape { shown, ..shape });
                } else if let Some(function) = self.waiting_too.remove(&its) {
                    self.enter_the_splits(globals, &Function { shown, ..function });
                }
            }
            if def.is_some_and(|d| d.body == DefBody::Withheld) {
                self.without_bodies.insert(holder);
            }
            let Some(def) = def.filter(|d| d.body != DefBody::Withheld) else {
                continue;
            };
            let Some(mut body) = def.body.term() else {
                continue;
            };
            if is_looked_through(&def.name) {
                self.looked.insert(holder, body);
            }
            if antt_text::copy::is_the_type_of_paths(ts, body)
                && antt_text::copy::takes_a_type_at_any_level(ts, def.level_params, def.ty)
            {
                self.paths.push(holder);
            }
            let mut made = body;
            while let Tm::Lam(_, under) | Tm::Let(_, _, _, under) = ts.get(made) {
                made = under;
            }
            if let Tm::Con(..) = ts.get(made) {
                self.short_for.insert(holder, body);
            }
            if let Some(([wrapper, below], given)) = Memo::wrapped_by(globals, holder) {
                self.wrappers.insert(wrapper.0, given);
                for (d, body) in [wrapper, below] {
                    self.looked.insert(d, body);
                    self.memos.insert(d);
                }
            }
            // (a definition that holds a sealed constant's body takes a proof first, which a call of the constant does not write)
            let takes_a_proof = matches!(ts.get(body), Tm::LamP(..));
            if let Tm::LamP(_, under) = ts.get(body) {
                body = under;
            }
            let (level_params, looked) = (def.level_params, (&self.looked, &self.wrappers));
            let shape = of_the_two_shapes(globals, holder, level_params, body)
                .or_else(|| that_computes(globals, looked, holder, level_params, body, None));
            let last = (shape.as_ref()).and_then(|(_, s)| s.computed.as_ref()?.through.last());
            if let Some(&d) = last.filter(|d| is_numbered(globals, **d))
                && let Some(its) = self.looked.get(&d)
                && let Some((of, takes)) = an_eliminator_alone(ts, *its)
                && let called = Some((d, of, takes))
                && let Some((_, it)) =
                    that_computes(globals, looked, holder, level_params, body, called)
            {
                self.to_be_called.insert(holder, (d, it));
            }
            // (Only of a function by cases, or of what antt numbered for one. `f x = ℕ.rec_below P (λ y H. plus y y) x` matches on nothing: its λ is no match's step.)
            let numbered = is_numbered(globals, holder);
            if shape.is_some() || numbered {
                let steps = (&mut self.steps, &mut self.named_steps);
                steps_in(globals, looked, (body, numbered), steps, PAIRS);
            }
            let Some((sort, shape)) = shape else {
                let function = Function::with_no_shape(ts, holder, level_params, body);
                match (function, lifted_out(&def.name), takes_a_proof) {
                    (Some(function), true, _) => _ = self.waiting_too.insert(holder, function),
                    (Some(function), false, false) if !numbered => {
                        self.enter_the_splits(globals, &function);
                    }
                    _ => {}
                }
                continue;
            };
            // (a definition that antt made to hold a body is shown by no name of its own)
            match (lifted_out(&def.name), takes_a_proof) {
                (true, _) => _ = self.waiting.insert(holder, (sort, shape)),
                (false, false) => self.enter(globals, sort, shape),
                (false, true) => {}
            }
        }
    }
}

/// The [`Shape`] of the definition `holder`, whose body is `body` (under the proof that it takes first, if it takes one), if the body has one of the two shapes as it
/// stands, and the sort that it eliminates.
fn of_the_two_shapes(
    globals: &dyn Source,
    holder: DefId,
    level_params: u32,
    mut body: TmId,
) -> Option<(SortRef, Shape)> {
    let ts = globals.terms();
    let (mut over, mut kept) = (0, Vec::new());
    while let Tm::Lam(_, b) = ts.get(body) {
        (body, over) = (b, over + 1);
        if super::termmap::keeps_an_annotation(ts, body)
            && let Tm::Let(_, _, _, under) = ts.get(body)
        {
            kept.push(over + kept.len());
            body = under;
        }
    }
    // the eliminator with its own arguments, how many binders there are in all, and, of the first shape, which of them each of `ā` is
    let (elim, binders, then, component) = match ts.get(body) {
        // (the clause compiler writes no typed binder)
        Tm::Let(..) if !kept.is_empty() => return None,
        Tm::Let(_, _, elim, rest) => {
            let (later, rest) = applies_its_let(ts, rest)?;
            let (_, then, component) = spine_through_a_component(ts, rest);
            // (Each of `ā` one of `r̄` or, past the `let`'s own binder, one of `p̄`: an argument that the function takes before a
            // parameter of the data type is bound ahead of the `let`. Or a constructor with no field: at an indexed family, compiled after the literature, each index equation has its
            // `Prim.refl`.)
            let binder = |a: &TmId| match ts.get(*a) {
                Tm::Var(Ix(j)) if (j as usize) < later => Some(Ok(over + later - 1 - j as usize)),
                Tm::Var(Ix(j)) => {
                    ((over + later).checked_sub(j as usize).filter(|k| *k < over)).map(Ok)
                }
                Tm::Con(_, fields) if fields.is_empty() => Some(Err(*a)),
                _ => None,
            };
            let then = (then.iter().map(binder)).collect::<Option<Vec<Result<usize, TmId>>>>()?;
            (elim, over + later, Some(then), component)
        }
        Tm::App(..) => (body, over, None, None),
        _ => return None,
    };
    let (mut head, mut own) = spine(ts, elim);
    // (the eliminator wrapped: what is read from here on is the wrapper's last argument)
    let memo = match (ts.get(head), own.last().map(|step| spine(ts, *step))) {
        (Tm::Def(wrapper, _), Some((step, its_own)))
            if then.is_some() && matches!(ts.get(step), Tm::Elim(..)) =>
        {
            let memo = Memo::of(globals, wrapper, own.len())?;
            (head, own) = (step, its_own);
            Some(memo)
        }
        _ => None,
    };
    let Tm::Elim(sort, levels) = ts.get(head) else {
        return None;
    };
    let data = globals.data(sort.data)?;
    // (Of the first shape the `let` holds the eliminator with its own arguments and no more. Of the second, what follows them is
    // `ā`, which stands beneath the very binders that they stand beneath.)
    let by_cases = then.is_some();
    // (Each of `ā` one of the binders, and none of them twice. But at an indexed family, of the first shape: there an index may stand in `ā` again, and a `Prim.refl`.)
    let then: Option<Vec<Result<usize, TmId>>> = match then {
        Some(then) if own.len() == data.elim_shared() => Some(then),
        None if own.len() > data.elim_shared() => (own.split_off(data.elim_shared()).iter())
            .map(|a| match ts.get(*a) {
                Tm::Var(Ix(j)) => binder_at(binders, &kept, j as usize).map(Ok),
                _ => None,
            })
            .collect(),
        _ => return None,
    };
    let then = then?;
    let indices = data.sorts.get(sort.sort as usize)?.nindices as usize;
    let again = |k: usize| then[k].is_ok() && then[..k].contains(&then[k]);
    if (indices == 0 || !by_cases) && (0..then.len()).any(|k| then[k].is_err() || again(k)) {
        return None;
    }
    let then: Vec<Then> = (0..then.len())
        .map(|k| match then[k] {
            Ok(binder) if again(k) => Then::Again(binder),
            Ok(binder) => Then::Binder(binder),
            // (it mentions no variable, so it is a part of the pattern wherever it stands)
            Err(tm) => Then::Is(Part {
                tm,
                at: Scope::default(),
            }),
        })
        .collect();
    // (after the eliminator's own arguments come the sort's indices, and then what is eliminated)
    let matched = Some(indices)
        // (a component is taken of what the eliminator gives for what it eliminates, and the memo is handed to that)
        .filter(|indices| component.is_none_or(|(_, after)| after == indices + 1))
        .filter(|indices| (memo.as_ref()).is_none_or(|memo| memo.after == indices + 1))
        .and_then(|indices| then.get(indices))
        .and_then(|then| then.binder())?;
    // (Of a function by cases alone. Each must be a definition that antt made and numbered, `<function>.@<k>`, which no text can name: a
    // written `elim`, or a case that is a bare reference, can name a definition that another function, declared later, names too.)
    let family = (own[data.params.len()..].iter())
        .map(|a| match ts.get(spine(ts, *a).0) {
            Tm::Def(d, _) if by_cases && is_numbered(globals, d) => Some(d),
            _ => None,
        })
        .collect();
    let shape = Shape {
        shown: holder,
        name: None,
        holder,
        level_params,
        binders,
        over,
        kept,
        levels,
        own,
        then,
        matched,
        component,
        family,
        memo,
        computed: None,
        inside: None,
        paths: Vec::new(),
    };
    Some((sort, shape))
}

/// Each case of `shape` that is one of the function's binders, applied to distinct variables of the case and then to just the constructor's dimensions, `λ x̄ ī. h ā ī`, where no other part
/// of the eliminator names that binder: the binder, and the constructor's type.
#[expect(
    clippy::disallowed_methods,
    reason = "as for `Index::extend`, whose helper it is"
)]
fn cases_that_are_a_path(globals: &Globals, sort: SortRef, shape: &Shape) -> Vec<(usize, TmId)> {
    let (ts, way) = (globals.terms(), shape.way());
    let variable = |t: TmId| match ts.get(t) {
        Tm::Var(Ix(i)) => Some(i),
        _ => None,
    };
    let of = |data: &antt_terms::data::DataDecl, con: &antt_terms::data::ConDecl| {
        let case = data.nparams() + data.nsorts() + con.method_index as usize;
        let (mut body, mut under, mut cube) = (*shape.own.get(case)?, 0, 0);
        while let node @ (Tm::Lam(_, b) | Tm::ExtLam(_, b)) = ts.get(body) {
            cube += u32::from(matches!(node, Tm::ExtLam(..)));
            (body, under) = (b, under + 1);
        }
        let Tm::ExtApp(run) = ts.get(body) else {
            return None;
        };
        let (path, dims) = ts.ext_app_parts(run);
        let (head, args) = spine(ts, path);
        let args = args.into_iter().map(variable).collect::<Option<Vec<_>>>()?;
        let apart = |j: usize| (cube..under).contains(&args[j]) && !args[..j].contains(&args[j]);
        let at_its_own = (dims.into_iter().map(variable)).eq((0..con.dims).rev().map(Some));
        let h = variable(head)?.checked_sub(under)?;
        let naming = (shape.own.iter()).filter(|part| antt_text::print::occurs(ts, **part, h));
        (cube == con.dims && at_its_own && (0..args.len()).all(apart) && naming.count() == 1)
            .then_some(())?;
        // (not through a `let`, whose value other parts may name)
        let beyond = way.look(way.at, h).err()?;
        let binder = binder_at(shape.over, &shape.kept, beyond as usize)?;
        Some((binder, con.ctor_ty))
    };
    (globals.data(sort.data)).map_or(Vec::new(), |data| {
        data.cons.iter().filter_map(|con| of(data, con)).collect()
    })
}

/// Whether antt made and numbered the definition `d`, `<function>.@<k>`. No text can write such a name.
fn is_numbered(globals: &dyn Source, d: DefId) -> bool {
    (globals.def(d)).is_some_and(|def| numbered_by_antt(&def.name))
}

/// Puts into `steps` ([`Index::steps`]) each step that `t`, a definition's body, hands to a data type's `rec_below` where a match can stand: at its head, beneath λs, `let`s, annotations and
/// projections; in the value of a `let` whose variable stands so ([`applies_its_let`]); among the arguments of what stands so, if that is an eliminator (its cases) or a definition that is
/// looked through (`Prim.J`'s case, a numbered definition's arguments, a `rec_below`'s own step, in which a further one may stand); and in a field of a record value that stands so (a block's
/// step gives a tuple). It reads no other definition's body: each is walked when it is entered. `looked`, `wrappers`: [`Index::looked`], [`Index::wrappers`]. `left`: how many nodes it may look at.
/// A step that is a definition of its own goes into `named` ([`Index::named_steps`]). `numbered`: `t` is the body of a definition that antt numbered, which may be such a step: the `let`s above
/// its λs hold eliminators, and a numbered definition that it calls by a `let` holds its first split.
fn steps_in(
    globals: &Globals,
    (looked, wrappers): (&Map<DefId, TmId>, &Map<DefId, usize>),
    (t, numbered): (TmId, bool),
    (steps, named): (&mut crate::hash::Set<TmId>, &mut crate::hash::Set<DefId>),
    mut left: u32,
) {
    let ts = globals.terms();
    let called = |t: TmId| match ts.get(spine(ts, t).0) {
        Tm::Def(d, _) if is_numbered(globals, d) => Some(d),
        _ => None,
    };
    // (a list of what is still to be looked at, and no recursion: a body nests as deep as its author likes)
    let (mut todo, mut above) = (vec![t], t);
    loop {
        above = match ts.get(above) {
            Tm::Lam(_, of) if numbered => of,
            Tm::Let(_, _, value, of) if numbered => {
                todo.push(value);
                of
            }
            _ => break,
        };
    }
    while let Some(t) = todo.pop() {
        let Some(fewer) = left.checked_sub(1) else {
            return;
        };
        left = fewer;
        match ts.get(t) {
            Tm::Lam(_, of) | Tm::LamP(_, of) | Tm::ExtLam(_, of) | Tm::The(_, of) => todo.push(of),
            // (A `let`'s variable at the head of what follows is read as its value: the root's `let f.@elim = elim … in λ r̄. f.@elim ā` holds the function's eliminator, with its cases. No other
            // `let`'s value is walked: there stands a right-hand side, and no match.)
            Tm::Let(_, _, value, of) => {
                if applies_its_let(ts, of).is_some() {
                    named.extend(called(value).filter(|_| numbered));
                    todo.push(value);
                }
                todo.push(of);
            }
            Tm::Proj(of, _) => todo.push(of),
            Tm::ExtApp(run) => todo.push(ts.arg(run, 0)),
            Tm::Rec(fields) => todo.extend((0..fields.len()).map(|k| ts.field(fields, k).1)),
            Tm::App(..) => {
                let (head, args) = spine(ts, t);
                if let Tm::Def(d, _) = ts.get(head)
                    && let Some(step) = wrappers.get(&d).and_then(|given| args.get(given - 1))
                {
                    // (the eliminator of its first split can be bound above its λs)
                    let mut step = *step;
                    while let Tm::Let(_, _, _, of) = ts.get(step) {
                        step = of;
                    }
                    match ts.get(step) {
                        Tm::Lam(_, beneath) => _ = steps.insert(beneath),
                        _ => named.extend(called(step)),
                    }
                }
                // (not the arguments of a user's own definition: there stands a clause's right-hand side, and no match)
                match ts.get(head) {
                    Tm::Elim(..) => todo.extend(args),
                    Tm::Def(d, _) if looked.contains_key(&d) => todo.extend(args),
                    _ => {}
                }
            }
            _ => {}
        }
    }
}

/// Whether a pattern is looked through a definition of this whole name, where it stands at the head of what is computed ([`head_form`]): one that antt made and
/// numbered, `Prim.J` or `Prim.J'`. With a data type's `rec_below` and `below` ([`Memo::wrapped_by`], which goes by more than their names: a user may call a function `below`), those are
/// what the compiler of matches puts around a function's eliminator.
///
/// To look through ANY definition that has a body would be as sound: it is a conversion. This only keeps the user's own definitions shut, so that
/// `double n = plus n n` gets no shape of its own, and `plus n n` is not shown as `double n`. (For the same reason a body that passes only `Prim.J` or a `below` gets none: [`that_computes`].)
fn is_looked_through(name: &str) -> bool {
    matches!(name, "Prim.J" | "Prim.J'") || numbered_by_antt(name)
}

/// The [`Shape`] of the definition `holder`, whose body is `body` (under the proof that it takes first, if it takes one), if the body computes to an eliminator that is
/// stuck on one of its binders ([`Computed`]), and the sort that it eliminates. `looked`, `wrappers`: [`Index::looked`], [`Index::wrappers`]. `called`: the steps end at that definition
/// ([`Index::called`]), with what [`an_eliminator_alone`] says of it.
#[expect(
    clippy::disallowed_methods,
    reason = "as for `Index::extend`, whose helper it is: an answer that goes by the definitions that were looked through lists them"
)]
fn that_computes(
    globals: &Globals,
    (looked, wrappers): (&Map<DefId, TmId>, &Map<DefId, usize>),
    holder: DefId,
    level_params: u32,
    mut body: TmId,
    called: Option<(DefId, SortRef, usize)>,
) -> Option<(SortRef, Shape)> {
    let ts = globals.terms();
    let mut over = 0;
    while let Tm::Lam(_, b) = ts.get(body) {
        (body, over) = (b, over + 1);
    }
    let steps = Steps {
        ts,
        looked,
        globals: Some(globals),
        short_for: None,
        keeps: called.map(|(d, ..)| d),
        stops_at: None,
    };
    let (mut way, mut pending, mut through) = (Way::default(), Vec::new(), Vec::new());
    let whole = Part {
        tm: body,
        at: Scope::default(),
    };
    let count = (&mut { STEPS }, &mut through);
    let head = head_form(&steps, &mut way, whole, &mut pending, count)?;
    let (sort, levels) = match (ts.get(head.tm), called) {
        (Tm::Elim(sort, levels), None) => (sort, levels),
        (Tm::Def(d, levels), Some((kept, sort, _))) if d == kept => (sort, levels),
        _ => return None,
    };
    let data = globals.data(sort.data)?;
    let indices = data.sorts.get(sort.sort as usize)?.nindices as usize;
    // (the first argument is the last of `pending`)
    pending.reverse();
    let shared = called.map_or(data.elim_shared(), |(.., takes)| takes);
    if pending.len() <= shared {
        return None;
    }
    let after = pending.split_off(shared);
    // (the eliminator's own arguments are written with it)
    let own = (pending.iter())
        .map(|own| match own {
            Pending::Arg(part) if part.at == head.at => Some(part.tm),
            _ => None,
        })
        .collect::<Option<Vec<TmId>>>()?;
    let (mut then, mut component) = (Vec::new(), None);
    for next in after {
        match next {
            Pending::Arg(part) => {
                let part = way.resolved(ts, part);
                let binder = match ts.get(part.tm) {
                    Tm::Var(Ix(i)) => (way.look(part.at, i).err())
                        .and_then(|beyond| binder_at(over, &[], beyond as usize)),
                    _ => None,
                };
                let anew = |k: &usize| !then.iter().any(|t: &Then| t.binder() == Some(*k));
                then.push(
                    match (binder.filter(anew), memo_of(globals, looked, part)) {
                        (Some(k), _) => Then::Binder(k),
                        (None, Some(params)) => Then::Memo { memo: part, params },
                        (None, None) => Then::Is(part),
                    },
                );
            }
            // (a component is taken of what the eliminator gives for what it eliminates)
            Pending::Proj(k) if component.is_none() && then.len() == indices + 1 => {
                component = Some((k, then.len()));
            }
            Pending::Proj(_) | Pending::Handed(_) => return None,
        }
    }
    let matched = then.get(indices)?.binder()?;
    // A body that IS its eliminator, by no step, applied to binders alone, has the second of the two shapes, and `of_the_two_shapes` has answered for it. Any other body that passes no
    // definition is known: a written `elim q [ … ]`, which is compiled to `let x : Y = q in elim … x`, with or without a `let` of the author's before it; and a match at an indexed family,
    // which is bare and is applied to more than binders.
    let only_binders = then.iter().all(|t| t.binder().is_some());
    if through.is_empty() && !way.annotated && head.at.env == 0 && only_binders {
        return None;
    }
    // (Around a whole function the compiler of matches puts a definition that antt numbered, or a data type's `rec_below`. A body that passes neither, but only `Prim.J` or a `below`,
    // is a user's own, `id_to_path q = Prim.J … q`. It stays shut, as `double n = plus n n` does.)
    let stands_around_a_function = |d: &DefId| is_numbered(globals, *d) || wrappers.contains_key(d);
    if !through.is_empty() && !through.iter().any(stands_around_a_function) {
        return None;
    }
    // What tells the functions of one `mutual` block: over a `mutual` signature they name one numbered definition for each motive and case; at one data type their
    // bodies are components of one numbered definition.
    let numbered = |d: &DefId| is_numbered(globals, *d);
    let family = (own.iter().skip(data.params.len()))
        .map(|a| match ts.get(spine(ts, *a).0) {
            Tm::Def(d, _) => Some(d).filter(numbered),
            _ => None,
        })
        .collect::<Option<Box<[DefId]>>>()
        .or_else(|| {
            // (the first that is passed: further in, each function has definitions of its own)
            let shared = through.iter().copied().find(numbered)?;
            Some(Box::from([shared]))
        });
    let shape = Shape {
        shown: holder,
        name: None,
        holder,
        level_params,
        binders: over,
        over,
        kept: Vec::new(),
        levels,
        own,
        then,
        matched,
        component,
        family,
        memo: None,
        computed: Some(Computed {
            binds: way.binds,
            frames: way.frames,
            at: head.at,
            through,
        }),
        inside: None,
        paths: Vec::new(),
    };
    Some((sort, shape))
}

/// If `body` is `λ p̄. let f.@elim = elim D ℓ̄ ps P m̄ in f.@elim`: the sort that is eliminated, and how many `p̄` there are.
fn an_eliminator_alone(ts: &Terms, mut body: TmId) -> Option<(SortRef, usize)> {
    let mut takes = 0;
    while let Tm::Lam(_, of) = ts.get(body) {
        (body, takes) = (of, takes + 1);
    }
    let Tm::Let(_, _, bound, of) = ts.get(body) else {
        return None;
    };
    match (ts.get(spine(ts, bound).0), ts.get(of)) {
        (Tm::Elim(sort, _), Tm::Var(Ix(0))) => Some((sort, takes)),
        _ => None,
    }
}

/// A function whose body may split its arguments: what [`splits_of`] starts from.
struct Function {
    /// as in [`Shape`]
    shown: DefId,
    holder: DefId,
    level_params: u32,
    binders: usize,
    family: Option<Box<[DefId]>>,
    /// it has a [`Shape`], by which its own eliminator is known
    shaped: bool,
}

impl Function {
    fn of(shape: &Shape) -> Function {
        Function {
            shown: shape.shown,
            holder: shape.holder,
            level_params: shape.level_params,
            binders: shape.binders,
            family: shape.family.clone(),
            shaped: true,
        }
    }

    /// Of the definition `holder`, which has no [`Shape`], if its body is `λ p̄. let f.@elim = elim … in λ r̄. f.@elim ā` all the same: an index in `ā` is no variable, `vhead : Vec A (suc n) → A`.
    fn with_no_shape(ts: &Terms, holder: DefId, level_params: u32, body: TmId) -> Option<Function> {
        let (mut body, mut over) = (body, 0);
        while let Tm::Lam(_, under) = ts.get(body) {
            (body, over) = (under, over + 1);
        }
        let Tm::Let(_, _, value, rest) = ts.get(body) else {
            return None;
        };
        let (later, _) = applies_its_let(ts, rest)?;
        matches!(ts.get(spine(ts, value).0), Tm::Elim(..)).then_some(Function {
            shown: holder,
            holder,
            level_params,
            binders: over + later,
            family: None,
            shaped: false,
        })
    }
}

/// What [`splits_of`] finds.
#[derive(Default)]
struct Splits {
    /// for the match on terms: [`Index::inside`]
    shapes: Vec<(SortRef, Shape)>,
    /// for the lookup by a closure: [`Index::typed_clauses`]
    clauses: Vec<(Eliminator, EliminatorOf)>,
    /// [`Index::at_a_memo`]
    at_a_memo: Option<(DefId, Shape)>,
}

impl Splits {
    /// The result when the walk ran out of steps. The match needs every eliminator of the function to know that one alone fits ([`Asking::call_of`]), so it gets no [`Self::shapes`].
    /// The lookup by a closure and [`Self::at_a_memo`] keep their entries.
    fn cut_short(self) -> Splits {
        Splits {
            shapes: Vec::new(),
            ..self
        }
    }
}

/// The eliminators by which `function` splits its arguments, however deep, each with the call at constructors that comes to it ([`Inside`]). `looked`, `memos`, `wrappers`: those of the [`Index`].
///
/// The function is applied to variables and brought to its head form. An eliminator that is stuck on a variable splits it: the case of each constructor with no dimension fires ([`case_at`]), and
/// the result is brought to its head form in turn. A `rec_below` at the head is opened, and the walk goes on. A hypothesis or a `below` at the head ends that path, and so does, inside a case, an
/// `elim` that is written with no motive. Each step keeps the term convertible, but that does not make a shown call well typed: [`OnTheWay::is_sure`], [`Asking::is_well_typed`].
#[expect(
    clippy::disallowed_methods,
    clippy::disallowed_fields,
    reason = "as for `Index::extend`, whose helper it is: an answer that goes by the function's body lists it, and what was looked through"
)]
fn splits_of(
    globals: &Globals,
    looked: &Map<DefId, TmId>,
    (memos, wrappers): (&crate::hash::Set<DefId>, &Map<DefId, usize>),
    function: &Function,
) -> Splits {
    let (ts, mut found) = (globals.terms(), Splits::default());
    let body = globals.def(function.holder).and_then(|def| def.body.term());
    let ty = globals.def(function.shown).map(|def| def.ty);
    let (Some(body), Some(mut ty)) = (body, ty) else {
        return found;
    };
    let mut whole = OnTheWay {
        way: Way {
            split: vec![None; function.binders],
            ..Way::default()
        },
        head: Part {
            tm: body,
            at: Scope::default(),
        },
        pending: (0..function.binders)
            .rev()
            .map(|k| Pending::Handed(Bind::Variable(k)))
            .collect(),
        through: Vec::new(),
        variables: Vec::new(),
        anew: Vec::new(),
        only_by_values: false,
    };
    // (a definition that holds a sealed constant's body takes a proof first, and the constant has the type `A [ψ ↦ u]`)
    if let Tm::LamP(..) = ts.get(body) {
        whole.pending.push(Pending::Handed(Bind::Unknown));
    }
    ty = unsealed(ts, ty);
    let mut at = Scope::default();
    for k in 0..function.binders {
        let Tm::Pi(_, domain, rest) = ts.get(ty) else {
            return found;
        };
        whole.declare(ts, Part { tm: domain, at });
        at = whole.way.beneath(at, Bind::Variable(k));
        ty = rest;
    }
    let steps = Steps {
        ts,
        looked,
        globals: Some(globals),
        short_for: None,
        keeps: None,
        stops_at: Some(memos),
    };
    let (mut todo, mut left) = (vec![whole], PAIRS);
    while let Some(mut here) = todo.pop() {
        let count = (&mut left, &mut here.through);
        let Some(head) = head_form(&steps, &mut here.way, here.head, &mut here.pending, count)
        else {
            return found.cut_short();
        };
        // (inside a case it is the clause's right-hand side: the clause has fired, and what its author wrote is shown)
        let first = here.way.split.iter().all(Option::is_none);
        if std::mem::take(&mut here.way.written) && !first {
            continue;
        }
        let (sort, levels) = match ts.get(head.tm) {
            Tm::Elim(sort, levels) => (sort, levels),
            // (`Y.rec_below p̄ P F ī x` is `F ī x (Y.below p̄ P F ī x)`, and the memo comes back to `F`)
            Tm::Def(d, levels) => {
                let memo = (wrappers.get(&d)).and_then(|given| Memo::of(globals, d, *given));
                if let Some(memo) = memo
                    && let Some(rest) = here.pending.len().checked_sub(memo.binders)
                    && let (all, Some(own)) = (here.pending.clone(), here.own(rest, head.at))
                {
                    let (motive, indices) = (memo.binders - 2, memo.after - 1);
                    let untouched = here.variables.iter().all(|v| !v.moved);
                    let types = (&own[..motive], own[motive]);
                    here.passes(globals, types, (indices, true), rest);
                    here.through.extend([memo.wrapper, memo.below]);
                    if untouched {
                        let at = (head.at, levels, indices);
                        let shape = here.shape(&steps, function, &own, at);
                        found.at_a_memo = shape.map(|shape| (memo.below, shape));
                    }
                    (here.head, here.pending) = (head, all);
                    todo.push(here);
                }
                continue;
            }
            _ => continue,
        };
        let Some(data) = globals.data(sort.data) else {
            continue;
        };
        let of_the_sort = &data.sorts[sort.sort as usize];
        let indices = of_the_sort.nindices as usize;
        let Some(rest) = (here.pending.len()).checked_sub(data.elim_shared() + indices + 1) else {
            continue;
        };
        // the eliminator's own arguments, which are written with it; what is left are the indices, what it eliminates, and what it is applied to after that
        let own = here.own(rest + indices + 1, head.at);
        let matched = here.way.variable(ts, here.pending[rest]);
        let (Some(own), Some(matched)) = (own, matched) else {
            continue;
        };
        let motive = data.nparams() + sort.sort as usize;
        let types = (&own[..data.nparams()], own[motive]);
        here.passes(globals, types, (indices, false), here.pending.len());
        if let Tm::Lam(_, motive) = ts.get(own[motive].tm)
            && let Some(clause) = here.clause(ts, function, head.at, (matched, rest))
        {
            (found.clauses).push((
                eliminator(motive, sort.sort, own.iter().map(|it| it.tm)),
                clause,
            ));
        }
        if !(here.only_by_values || (first && function.shaped))
            && let Some(shape) = here.shape(&steps, function, &own, (head.at, levels, indices))
        {
            found.shapes.push((sort, shape));
        }
        here.pending.truncate(rest);
        here.only_by_values |= indices != 0;
        // (the types of the fields stand beneath the data type's parameters, and speak of its level parameters)
        let frame = (0..data.level_params as usize)
            .map(|i| here.way.level(head.at, &ts.level_arg(levels, i)))
            .collect::<Option<Vec<Level>>>();
        let Some(frame) = frame else {
            continue;
        };
        here.way.frames.push(frame);
        let mut params = Scope {
            env: 0,
            frame: here.way.frames.len() as u32,
        };
        for param in &own[..data.nparams()] {
            params = here.way.beneath(params, Bind::Let(*param));
        }
        for c in of_the_sort.cons.iter().rev() {
            let con = &data.cons[*c as usize];
            // (what is copied counts as steps do)
            let Some(fewer) = left.checked_sub(here.way.binds.len() as u32) else {
                return found.cut_short();
            };
            left = fewer;
            let (mut inner, mut at) = (here.clone(), params);
            let first = inner.variables.len();
            for k in 0..con.kinds.len() {
                let tm = ts.field(con.fields, k).1;
                inner.declare(ts, Part { tm, at });
                inner.way.split.push(None);
                at = inner.way.beneath(at, Bind::Variable(first + k));
            }
            inner.way.split[matched] = Some(Split {
                con: ConRef {
                    data: sort.data,
                    con: *c,
                },
                fields: first..first + con.kinds.len(),
            });
            let eliminator = (sort, levels, head.at);
            let (way, pending) = (&mut inner.way, &mut inner.pending);
            let split = Pending::Handed(Bind::Variable(matched));
            if let Some(case) = case_at(&steps, way, eliminator, &own, split, pending) {
                inner.head = case;
                todo.push(inner);
            }
        }
    }
    found
}

/// Where [`splits_of`] stands in a function's body.
#[derive(Clone)]
struct OnTheWay {
    way: Way,
    /// what is to be brought to its head form, and what it is applied to, the LAST first
    head: Part,
    pending: Vec<Pending>,
    /// the definitions that were looked through
    through: Vec<DefId>,
    variables: Vec<Variable>,
    /// the terms, no variables, that an eliminator or a `rec_below` on the way was applied to: a hypothesis or a memo can give something else in their place
    anew: Vec<Part>,
    /// A variable of an indexed type was split. Then only values tell whether the call is well typed, and the match on terms gets no shape.
    only_by_values: bool,
}

/// A variable of a call at constructors ([`Inside`]).
#[derive(Clone)]
struct Variable {
    /// An eliminator on the way eliminates it or hands it on, or a `rec_below` is applied to it. So a hypothesis or a memo can give it anew, and two binders that stand for it can hold two values.
    moved: bool,
    /// The variables that are mentioned by its declared type, and by each type at which it can be given anew. `None`: such a type mentions something else that can be given anew, or cannot be told.
    rests_on: Option<Vec<usize>>,
}

impl OnTheWay {
    fn declare(&mut self, ts: &Terms, declared: Part) {
        self.variables.push(Variable {
            moved: false,
            rests_on: self.mentioned(ts, &[declared], 0),
        });
    }

    /// The variables that `parts` mention, through what stands for the binders that they mention. They stand beneath `under` binders of a motive. `None`: one mentions such a binder, a term of
    /// [`Self::anew`], a hypothesis or a proof, or they are too large to tell.
    fn mentioned(&self, ts: &Terms, parts: &[Part], under: u32) -> Option<Vec<usize>> {
        let mut todo: Vec<(Part, u32)> = parts.iter().map(|part| (*part, under)).collect();
        let (mut found, mut left) = (Vec::new(), u64::from(PAIRS));
        while let Some((part, under)) = todo.pop() {
            let (free, visited) = antt_text::print::free_indices(ts, part.tm);
            left = left.checked_sub(visited)?;
            for i in free {
                match self.way.look(part.at, i.checked_sub(under)?) {
                    Ok(Bind::Variable(k)) => found.push(k),
                    Ok(Bind::Let(of)) if !self.anew.contains(&of) => todo.push((of, 0)),
                    _ => return None,
                }
            }
        }
        Some(found)
    }

    /// An eliminator or a `rec_below` is passed, whose own arguments begin with `params` and hold `motive`. `pending[..all]` holds what it is applied to, its first argument last: its
    /// `indices`, what it eliminates, and what it hands on. `binds_them`: the step of a `rec_below` binds the indices too; the case of an eliminator does not.
    fn passes(
        &mut self,
        globals: &Globals,
        (params, motive): (&[Part], Part),
        (indices, binds_them): (usize, bool),
        all: usize,
    ) {
        let ts = globals.terms();
        // (the domains of a motive that is written out, `λ ī y. (z₁ : C₁) → …`)
        let (mut domains, mut rest) = (Vec::new(), motive.tm);
        for k in 0..all {
            rest = match (k > indices, ts.get(rest)) {
                (false, Tm::Lam(_, under)) => under,
                (true, Tm::Pi(_, tm, under)) => {
                    domains.push(Part { tm, ..motive });
                    under
                }
                _ => break,
            };
        }
        let handed = || self.pending[..all].iter().rev().enumerate();
        let asked = |k: usize| -> Vec<Result<bool, Name>> {
            (handed().skip(indices + 1))
                .map(|(j, next)| match next {
                    Pending::Proj(component) => Err(*component),
                    _ => Ok(j == k),
                })
                .collect()
        };
        for (k, next) in handed().skip(if binds_them { 0 } else { indices }) {
            match (self.way.variable(ts, *next), *next) {
                (Some(variable), _) => {
                    // (what the type mentions at which it is given anew, if that type is the same each time)
                    let fixed = || fixed_types(globals, (motive.tm, indices + 1), &asked(k));
                    let more = match k.checked_sub(indices + 1).map(|j| domains.get(j)) {
                        Some(Some(domain)) => self.mentioned(ts, &[*domain], k as u32),
                        Some(None) if fixed() => self.mentioned(ts, &[motive], 0),
                        None if indices == 0 => self.mentioned(ts, params, 0),
                        _ => None,
                    };
                    let variable = &mut self.variables[variable];
                    variable.moved = true;
                    variable.rests_on = (variable.rests_on.take().zip(more))
                        .map(|(known, more)| [known, more].concat());
                }
                (None, Pending::Arg(part)) => self.anew.push(part),
                (None, _) => {}
            }
        }
    }

    /// Whether the variable `k` is sure to have its declared type at the call's values, whatever a hypothesis or a memo has given anew. It is, if every type at which it can have got a value
    /// mentions only variables that have not moved: each of those has the one value that the call gives it.
    fn is_sure(&self, k: usize) -> bool {
        (self.variables[k].rests_on.as_ref())
            .is_some_and(|on| on.iter().all(|other| !self.variables[*other].moved))
    }

    /// The call that is proposed for the eliminator that was passed last, which stands at `at`, eliminates `matched` and is then applied to the first `after` of `pending`. A variable is looked for where
    /// it was last handed on. `None` if one stands nowhere, a component is taken, or the levels of a closure there are not those of the call.
    fn clause(
        &self,
        ts: &Terms,
        function: &Function,
        at: Scope,
        (matched, after): (usize, usize),
    ) -> Option<EliminatorOf> {
        let own = |(i, l): (usize, &Level)| *l == Level::param(LevelParam(i as u32), 0);
        let levels = (at.frame.checked_sub(1)).map(|k| &self.way.frames[k as usize]);
        let handed = &self.pending[..after];
        if handed.iter().any(|next| matches!(next, Pending::Proj(_)))
            || levels.is_some_and(|levels| {
                levels.len() != function.level_params as usize
                    || !levels.iter().enumerate().all(own)
            })
        {
            return None;
        }
        // (what each entry of the evaluator's environment holds there, the innermost first)
        let (mut holds, mut place) = (Vec::new(), at.env);
        while let Some(k) = place.checked_sub(1) {
            let (bind, out) = self.way.binds[k as usize];
            holds.push(match bind {
                Bind::Let(part) => self.way.variable(ts, Pending::Arg(part)),
                bind => self.way.variable(ts, Pending::Handed(bind)),
            });
            place = out;
        }
        let (mut args, mut unsure) = (Vec::new(), Vec::new());
        let mut todo: Vec<(usize, bool)> =
            (0..function.binders).rev().map(|k| (k, false)).collect();
        while let Some((k, fields_done)) = todo.pop() {
            let is_it = |next: &Pending| self.way.variable(ts, *next) == Some(k);
            args.push(match &self.way.split[k] {
                Some(split) if fields_done => {
                    ArgumentFrom::Con(split.con, split.fields.len() as u32)
                }
                Some(split) => {
                    todo.push((k, true));
                    todo.extend(split.fields.clone().rev().map(|field| (field, false)));
                    continue;
                }
                None if k == matched => ArgumentFrom::StuckOn,
                None => match handed.iter().rev().position(is_it) {
                    Some(j) => ArgumentFrom::After(j as u32),
                    None => {
                        let index = holds.iter().position(|held| *held == Some(k))?;
                        ArgumentFrom::Env((holds.len() - 1 - index) as u32)
                    }
                },
            });
            unsure.push(!self.is_sure(k));
        }
        Some(EliminatorOf {
            function: function.shown,
            env: holds.len() as u32,
            after: after as u32,
            args,
            proposed: true,
            unsure,
            holds_no_more: false,
            recurses_on: Vec::new(),
        })
    }

    /// Takes off `pending` all but its first `rest`: the own arguments of what stands at `at`, if they are written with it.
    fn own(&mut self, rest: usize, at: Scope) -> Option<std::sync::Arc<[Part]>> {
        (self.pending.drain(rest..).rev())
            .map(|own| match own {
                Pending::Arg(part) if part.at == at => Some(part),
                _ => None,
            })
            .collect()
    }

    /// The shape of what was passed last, for the match on terms. It stands at `at` with its `levels` and its own arguments `own`, and is applied to all of `pending`, of which so many
    /// are `indices`. `None`: a component is taken elsewhere than [`Self::applied_to`] allows, or what is eliminated
    /// is no new variable.
    fn shape(
        &self,
        steps: &Steps<'_>,
        function: &Function,
        own: &[Part],
        (at, levels, indices): (Scope, LevelArgs, usize),
    ) -> Option<Shape> {
        let (then, component) = self.applied_to(steps.ts, indices)?;
        let matched = then.get(indices)?.binder()?;
        Some(Shape {
            shown: function.shown,
            name: None,
            holder: function.holder,
            level_params: function.level_params,
            binders: function.binders,
            over: 0,
            kept: Vec::new(),
            levels,
            own: own.iter().map(|part| part.tm).collect(),
            then,
            matched,
            component,
            family: function.family.clone(),
            memo: None,
            computed: Some(Computed {
                binds: self.way.binds.clone(),
                frames: self.way.frames.clone(),
                at,
                through: self.through.clone(),
            }),
            inside: Some(Inside {
                split: self.way.split.clone(),
                hypotheses: self.way.hypotheses.clone(),
                indices,
            }),
            paths: Vec::new(),
        })
    }

    /// [`Shape::then`] and [`Shape::component`] of the eliminator that was passed last, of a sort with so many `indices`. `None`: a component is taken anywhere but directly of what
    /// the eliminator gives for what it eliminates.
    fn applied_to(&self, ts: &Terms, indices: usize) -> Option<(Vec<Then>, Option<Component>)> {
        let (mut then, mut component) = (Vec::new(), None);
        for next in self.pending.iter().rev() {
            let anew = |k: &usize| !then.iter().any(|t: &Then| t.binder() == Some(*k));
            match (self.way.variable(ts, *next).filter(anew), *next) {
                (Some(k), _) => then.push(Then::Binder(k)),
                (None, Pending::Arg(part)) => then.push(Then::Is(part)),
                (None, Pending::Handed(bind)) => then.push(Then::Handed(bind)),
                (None, Pending::Proj(k)) if component.is_none() && then.len() == indices + 1 => {
                    component = Some((k, then.len()));
                }
                (None, Pending::Proj(_)) => return None,
            }
        }
        Some((then, component))
    }
}

/// If `part` is a course-of-values memo, `below q̄ F ī x`: how many parameters its data type has. It is such a memo if `below` is looked through and is `λ q̄ F. elim …`, an eliminator with its
/// own arguments and no more, `q̄` are as many as the data type's parameters and one more, and `ī x` as many as the sort's indices and one more. (Read off the body, as
/// [`Memo::of`] does: it is by the body that a call unfolds to the application.)
#[expect(
    clippy::disallowed_methods,
    reason = "as for `Index::extend`, whose helper it is"
)]
fn memo_of(globals: &Globals, looked: &Map<DefId, TmId>, part: Part) -> Option<usize> {
    let ts = globals.terms();
    let (below, to_below) = spine(ts, part.tm);
    let Tm::Def(below, _) = ts.get(below) else {
        return None;
    };
    let (mut body, mut binders) = (*looked.get(&below)?, 0);
    while let Tm::Lam(_, b) = ts.get(body) {
        (body, binders) = (b, binders + 1);
    }
    let (eliminator, its_own) = spine(ts, body);
    let Tm::Elim(sort, _) = ts.get(eliminator) else {
        return None;
    };
    let data = globals.data(sort.data)?;
    let indices = data.sorts.get(sort.sort as usize)?.nindices as usize;
    (its_own.len() == data.elim_shared()
        && binders == data.nparams() + 2
        && to_below.len() == binders + indices + 1)
        .then(|| data.nparams())
}

/// What a part of a pattern is still applied to, or which component of it is still taken, while it is brought to its head form.
#[derive(Clone, Copy)]
enum Pending {
    Arg(Part),
    Proj(Name),
    /// an argument for which no term stands written: a variable of a call at constructors, or what a case is handed for a recursive field ([`Inside`])
    Handed(Bind),
}

/// What [`head_form`] goes by.
struct Steps<'a> {
    ts: &'a Terms,
    /// [`Index::looked`]
    looked: &'a Map<DefId, TmId>,
    /// The session's data types, while a definition is entered in the index, and while an eliminator inside a case is asked about. `None`, while any other question is asked: no eliminator fires.
    globals: Option<&'a Globals>,
    /// [`Index::short_for`], where a part of the application is computed ([`Way::opens`])
    short_for: Option<&'a Map<DefId, TmId>>,
    /// the definition that heads the other side, while a question is asked: it is not looked through
    keeps: Option<DefId>,
    /// While [`splits_of`] follows a function's splits: the data types' `rec_below` and `below`, looked through only where the steps begin. While it is set, no hypothesis fires, and no eliminator
    /// at a variable that was split.
    stops_at: Option<&'a crate::hash::Set<DefId>>,
}

/// Brings `head`, a part of a pattern, applied as `pending` says (the LAST of `pending` first), to its head form, and leaves in `pending` what that is still applied to.
/// NOTHING IS BUILT: what stands for a binder that is passed is noted in `way`. The steps, each of them a conversion:
/// - δ, of a definition that is looked through ([`is_looked_through`]), which is added to `through`;
/// - β, at an abstraction over a proof too, and ζ; a variable for which something stands is that; `the A t` is `t`;
/// - a component of a record value is the field;
/// - an eliminator at a constructor with no field is that constructor's case (`Prim.J … Prim.refl`), while a definition is entered ([`Steps::globals`]); so is one, or a hypothesis, at a
///   variable that was split ([`case_at`]).
///
/// `left`: how many steps may still be taken. `None`: they gave out, or a level grew past what a level can hold.
fn head_form(
    steps: &Steps<'_>,
    way: &mut Way,
    mut head: Part,
    pending: &mut Vec<Pending>,
    (left, through): (&mut u32, &mut Vec<DefId>),
) -> Option<Part> {
    let (ts, start) = (steps.ts, head.tm);
    loop {
        *left = left.checked_sub(1)?;
        match (ts.get(head.tm), pending.last().copied()) {
            (Tm::App(f, u), _) => {
                pending.push(Pending::Arg(Part { tm: u, ..head }));
                head.tm = f;
            }
            (Tm::Proj(of, component), _) => {
                pending.push(Pending::Proj(component));
                head.tm = of;
            }
            (Tm::Let(_, _, value, body), _) => {
                way.written |= matches!(ts.get(body), Tm::App(_, x) if ts.get(x) == Tm::Var(Ix(0)))
                    && matches!(ts.get(spine(ts, body).0), Tm::Elim(..));
                let at = way.beneath(head.at, Bind::Let(Part { tm: value, ..head }));
                head = Part { tm: body, at };
            }
            // (a pattern that opens a record is compiled to `the (Π c̄. B) (λ c̄. rest) x.f₁ … x.fₙ`: the matches specification, 8.1)
            (Tm::The(_, of), _) => {
                head.tm = of;
                way.annotated = true;
            }
            // (`λ*:φ. t` too: a block with an `unfolding` line has numbered definitions that take a proof first, `f.k * x`)
            (Tm::Lam(_, body) | Tm::LamP(_, body), Some(Pending::Arg(argument))) => {
                pending.pop();
                let at = way.beneath(head.at, Bind::Let(argument));
                head = Part { tm: body, at };
            }
            (Tm::Lam(_, body) | Tm::LamP(_, body), Some(Pending::Handed(handed))) => {
                pending.pop();
                let at = way.beneath(head.at, handed);
                head = Part { tm: body, at };
            }
            (Tm::Rec(fields), Some(Pending::Proj(component))) => {
                let field = (0..fields.len()).map(|k| ts.field(fields, k));
                let Some((_, value)) = field.into_iter().find(|(name, _)| *name == component)
                else {
                    return Some(head);
                };
                pending.pop();
                head.tm = value;
            }
            (Tm::Var(Ix(i)), _) => match way.look(head.at, i) {
                Ok(Bind::Let(of)) => head = of,
                Ok(Bind::Hypothesis(h)) if steps.stops_at.is_none() => {
                    match hypothesis_fires(steps, way, h, pending) {
                        Some(case) => head = case,
                        None => return Some(head),
                    }
                }
                _ => return Some(head),
            },
            (Tm::Def(d, levels), _) => {
                let stops = head.tm != start && steps.stops_at.is_some_and(|at| at.contains(&d));
                let looked = steps.looked.get(&d);
                let Some(body) = looked.filter(|_| steps.keeps != Some(d) && !stops) else {
                    return Some(head);
                };
                let frame = (0..levels.len())
                    .map(|i| way.level(head.at, &ts.level_arg(levels, i)))
                    .collect::<Option<Vec<Level>>>()?;
                way.frames.push(frame);
                // (a definition's body stands beneath nothing)
                let at = Scope {
                    env: 0,
                    frame: way.frames.len() as u32,
                };
                head = Part { tm: *body, at };
                if !through.contains(&d) {
                    through.push(d);
                }
            }
            (Tm::Elim(sort, levels), _) => {
                match case_that_fires(steps, way, (sort, levels, head.at), pending) {
                    Some(case) => head = case,
                    None => return Some(head),
                }
            }
            _ => return Some(head),
        }
    }
}

/// If the eliminator of `sort`, applied as `pending` says, eliminates what [`Way::constructor`] reads as a constructor: its case for that constructor. While a function's splits are followed, a
/// variable that was split does not count. `pending` is then left with what the case is applied to.
#[expect(
    clippy::disallowed_methods,
    reason = "as for `Index::extend`; in a question it fires in a body that the answer lists, and that body names the data type"
)]
fn case_that_fires(
    steps: &Steps<'_>,
    way: &mut Way,
    (sort, levels, at): (SortRef, LevelArgs, Scope),
    pending: &mut Vec<Pending>,
) -> Option<Part> {
    let data = steps.globals?.data(sort.data)?;
    let taken = data.elim_shared() + data.sorts.get(sort.sort as usize)?.nindices as usize + 1;
    let rest = pending.len().checked_sub(taken)?;
    let eliminated = way.opened(steps, pending[rest]);
    way.constructor(steps.ts, eliminated)?;
    // (a binder that stands for a variable that was split can hold what the variable was at first)
    if steps.stops_at.is_some()
        && matches!(
            way.bind_of(steps.ts, pending[rest]),
            Some(Bind::Variable(_))
        )
    {
        return None;
    }
    let own = (pending[pending.len() - data.elim_shared()..].iter().rev())
        .map(|next| match next {
            Pending::Arg(part) => Some(*part),
            Pending::Proj(_) | Pending::Handed(_) => None,
        })
        .collect::<Option<_>>()?;
    let mut after = pending[..rest].to_vec();
    let case = case_at(steps, way, (sort, levels, at), &own, eliminated, &mut after)?;
    *pending = after;
    Some(case)
}

/// The case of an eliminator of `sort`, with the own arguments `own`, at `eliminated`, if that is a constructor with no dimension ([`Way::constructor`]). What the case is handed goes onto
/// `pending`: the fields, a recursive one followed by its hypothesis.
#[expect(clippy::disallowed_methods, reason = "as for `case_that_fires`")]
fn case_at(
    steps: &Steps<'_>,
    way: &mut Way,
    (sort, levels, at): (SortRef, LevelArgs, Scope),
    own: &std::sync::Arc<[Part]>,
    eliminated: Pending,
    pending: &mut Vec<Pending>,
) -> Option<Part> {
    use antt_terms::data::FieldKind;
    let data = steps.globals?.data(sort.data)?;
    let (c, fields) = way.constructor(steps.ts, eliminated)?;
    let con = (data.cons.get(c.con as usize))
        .filter(|con| c.data == sort.data && con.dims == 0 && con.kinds.len() == fields.len())?;
    for (field, kind) in fields.into_iter().zip(&con.kinds).rev() {
        match *kind {
            FieldKind::Ext => {}
            FieldKind::Rec {
                sort: of,
                arity: 0,
                indices,
            } => {
                let hypothesis = Bind::Hypothesis(way.hypotheses.len());
                pending.push(Pending::Handed(hypothesis));
                way.hypotheses.push(Hypothesis {
                    sort: SortRef { sort: of, ..sort },
                    levels,
                    at,
                    own: own.clone(),
                    indices: indices.len(),
                    field,
                });
            }
            FieldKind::Rec { .. } => pending.push(Pending::Handed(Bind::Unknown)),
        }
        pending.push(field);
    }
    Some(own[data.nparams() + data.nsorts() + con.method_index as usize])
}

/// [`case_at`] of the hypothesis `h`, a place in [`Way::hypotheses`], at its field.
fn hypothesis_fires(
    steps: &Steps<'_>,
    way: &mut Way,
    h: usize,
    pending: &mut Vec<Pending>,
) -> Option<Part> {
    let h = way.hypotheses[h].clone();
    let field = way.opened(steps, h.field);
    case_at(steps, way, (h.sort, h.levels, h.at), &h.own, field, pending)
}

/// The eliminators in the body of the function `shape`, which eliminates `sort`: its own, and each that a case is, however deep, under the λs of what
/// the function takes later. Each with the body of the λ that is its motive. Not looked into: the functions of a `mutual` block, whose motives
/// and cases are definitions ([`Index::families`]), an indexed type, and a function whose body only computes to its eliminator ([`Computed`]). (There a call is only proposed:
/// [`proposed_for`].)
#[expect(
    clippy::disallowed_fields,
    reason = "as for `Index::extend`, whose helper it is: an answer that goes by the function's body lists it"
)]
fn clauses_of(
    globals: &dyn Source,
    sort: SortRef,
    shape: &Shape,
) -> Vec<(Eliminator, EliminatorOf)> {
    let ts = globals.terms();
    let mut found = Vec::new();
    let Some(data) = globals.data(sort.data) else {
        return found;
    };
    let indices = data.sorts[sort.sort as usize].nindices as usize;
    if shape.component.is_some() || indices != 0 || shape.computed.is_some() {
        return found;
    }
    // (a definition that holds a sealed constant's body takes a proof first)
    let holds_a_proof = (globals.def(shape.holder))
        .and_then(|def| def.body.term())
        .is_some_and(|body| matches!(ts.get(body), Tm::LamP(..)));
    let lead = u32::from(holds_a_proof);
    // (the memo is the first argument after what is eliminated, and no argument of the call)
    let memo = u32::from(shape.memo.is_some());
    let args: Option<Vec<ArgumentFrom>> = (0..shape.binders)
        .map(
            |k| match shape.then.iter().position(|b| b.binder() == Some(k)) {
                Some(0) => Some(ArgumentFrom::StuckOn),
                Some(at) => Some(ArgumentFrom::After(at as u32 - 1 + memo)),
                None if k < shape.over => {
                    Some(ArgumentFrom::Env(lead + place_of(&shape.kept, k) as u32))
                }
                None => None,
            },
        )
        .collect();
    let Some(args) = args else {
        return found;
    };
    let root = EliminatorOf {
        function: shape.shown,
        env: lead + (shape.over + shape.kept.len()) as u32,
        after: shape.then.len() as u32 - 1 + memo,
        args,
        proposed: false,
        unsure: Vec::new(),
        holds_no_more: false,
        recurses_on: Vec::new(),
    };
    // (what the function's own eliminator is applied to, as far as it stands in the environment)
    let spine = (shape.then.iter().filter_map(|b| b.binder()))
        .filter(|b| *b < shape.over)
        .map(|b| lead + place_of(&shape.kept, b) as u32)
        .collect();
    let mut todo = vec![Entered {
        clause: root,
        own: shape.own.clone(),
        sort,
        rebuilt: spine,
        hangs: Vec::new(),
        memo: shape.memo.as_ref().map(|_| 0),
    }];
    let mut occurs = antt_text::print::Occurs::default();
    while let Some(entered) = todo.pop() {
        let Entered {
            clause,
            own,
            sort,
            rebuilt,
            hangs,
            memo,
        } = entered;
        let Some(data) = globals.data(sort.data) else {
            continue;
        };
        // A hypothesis and a Kan operation go on with the eliminator's closure, so its environment keeps what the call rebuilds as it was at first.
        // If the motive or a case mentions that, as a written `elim`'s can, or what hangs on it, the stuck eliminator is no call of the function.
        let hanging = hangs.iter().filter(|h| {
            rebuilt.contains(&h.on) || rebuilt[h.before..].iter().any(|level| *level < h.owner)
        });
        let stale: Vec<u32> = (rebuilt.iter().copied())
            .chain(hanging.map(|h| h.level))
            .collect();
        let mut mentions = |t: &TmId, level: &u32| occurs.ask(ts, *t, clause.env - 1 - level);
        if own
            .iter()
            .any(|t| stale.iter().any(|level| mentions(t, level)))
            || a_type_hangs_on_what_is_rebuilt(globals, shape.shown, &clause.args)
        {
            continue;
        }
        let motive = own.get(data.nparams() + sort.sort as usize);
        let Some(Tm::Lam(_, motive)) = motive.map(|p| ts.get(*p)) else {
            continue;
        };
        for c in &data.sorts[sort.sort as usize].cons {
            let con = &data.cons[*c as usize];
            let case = own[data.nparams() + data.nsorts() + con.method_index as usize];
            if con.dims == 0
                && let Some(inner) = clause_inside(
                    globals,
                    &clause,
                    case,
                    sort.data,
                    *c,
                    (&rebuilt, &hangs),
                    memo,
                )
            {
                todo.push(inner);
            }
        }
        let free: Vec<_> = (own.iter())
            .map(|t| antt_text::print::free_indices(ts, *t).0)
            .collect();
        let named = |level: u32| (free.iter()).any(|of| of.contains(&(clause.env - 1 - level)));
        let recurses_on: Vec<(u32, u32)> = (hangs.iter().filter(|h| named(h.level)))
            .map(|h| (h.level, h.on))
            .collect();
        let holds_no_more = clause.args.iter().all(|from| match from {
            ArgumentFrom::Env(level) => {
                named(*level) || recurses_on.iter().any(|it| it.1 == *level)
            }
            _ => true,
        });
        let clause = EliminatorOf {
            holds_no_more,
            recurses_on,
            ..clause
        };
        found.push((eliminator(motive, sort.sort, own.iter().copied()), clause));
    }
    found
}

/// The eliminator that `case` is, the case of `clause`'s eliminator for the constructor `c` of `data`, under its own λs and those of what
/// `clause`'s eliminator takes later. `rebuilt`, `hangs`: those of `clause`'s eliminator ([`Entered`]). `memo`: as there.
/// `None` if the case is nothing of the kind.
fn clause_inside(
    globals: &dyn Source,
    clause: &EliminatorOf,
    case: TmId,
    data: antt_terms::syntax::DataId,
    c: u32,
    (rebuilt, hangs): (&[u32], &[Hangs]),
    memo: Option<u32>,
) -> Option<Entered> {
    use antt_terms::data::FieldKind;
    let ts = globals.terms();
    let (mut body, mut env) = (case, clause.env);
    let mut under_a_lambda = |body: &mut TmId| {
        let Tm::Lam(_, under) = ts.get(*body) else {
            return None;
        };
        (*body, env) = (under, env + 1);
        Some(env - 1)
    };
    // the fields, a recursive one followed by its hypothesis
    let (mut fields, mut hangs) = (Vec::new(), hangs.to_vec());
    let of_this_case = Hangs {
        on: 0,
        level: 0,
        owner: clause.env,
        before: rebuilt.len(),
    };
    for kind in &globals.data(data)?.cons[c as usize].kinds {
        let field = under_a_lambda(&mut body)?;
        fields.push(field);
        if matches!(kind, FieldKind::Rec { .. }) {
            let level = under_a_lambda(&mut body)?;
            hangs.push(Hangs {
                on: field,
                level,
                ..of_this_case
            });
        }
    }
    // what the eliminator takes later, as far as the case binds it
    let mut bound = Vec::new();
    while (bound.len() as u32) < clause.after
        && let Some(level) = under_a_lambda(&mut body)
    {
        bound.push(level);
    }
    let memo_bound = memo.and_then(|k| bound.get(k as usize)).copied();
    if let Some(memo) = memo_bound {
        hangs.extend(fields.iter().map(|field| Hangs {
            on: *field,
            level: memo,
            ..of_this_case
        }));
    }
    let (head, mut own) = spine(ts, body);
    let Tm::Elim(sort, _) = ts.get(head) else {
        return None;
    };
    let inner = globals.data(sort.data)?;
    if inner.sorts[sort.sort as usize].nindices != 0 || own.len() <= inner.elim_shared() {
        return None;
    }
    // what it eliminates, and what it is applied to after that: variables, by their places in the environment
    let then: Vec<u32> = (own.split_off(inner.elim_shared()).iter())
        .map(|a| match ts.get(*a) {
            Tm::Var(Ix(i)) => env.checked_sub(i + 1),
            _ => None,
        })
        .collect::<Option<_>>()?;
    let taken = bound.len() as u32;
    let left = clause.after - taken;
    let con = antt_terms::syntax::ConRef { data, con: c };
    // (What the inner eliminator is applied to is found there, and not in the environment, which a hypothesis leaves as it was.)
    let at_its_place = |level: u32| match then.iter().position(|l| *l == level) {
        Some(0) => ArgumentFrom::StuckOn,
        Some(at) => ArgumentFrom::After(at as u32 - 1),
        None => ArgumentFrom::Env(level),
    };
    let mut args = Vec::new();
    for from in &clause.args {
        match *from {
            ArgumentFrom::Env(level) => args.push(at_its_place(level)),
            ArgumentFrom::StuckOn => {
                args.extend(fields.iter().map(|level| at_its_place(*level)));
                args.push(ArgumentFrom::Con(con, fields.len() as u32));
            }
            ArgumentFrom::After(k) => args.push(match bound.get(k as usize) {
                Some(level) => at_its_place(*level),
                None => ArgumentFrom::After(then.len() as u32 - 1 + k - taken),
            }),
            ArgumentFrom::Con(..) => args.push(*from),
        }
    }
    // which of what the inner eliminator takes later is the memo
    let memo = match memo_bound {
        Some(level) => (then.iter().skip(1).position(|l| *l == level)).map(|at| at as u32),
        None => memo.map(|k| then.len() as u32 - 1 + k - taken),
    };
    // (What it is applied to beside that must be an argument of the call. A hypothesis handed on would be computed anew by the call, perhaps differently.)
    let named = |k: u32| memo == Some(k) || args.contains(&ArgumentFrom::After(k));
    // (the call must tell what the eliminator is stuck on)
    let told = args.contains(&ArgumentFrom::StuckOn) && (0..then.len() as u32 - 1).all(named);
    told.then(|| {
        let clause = EliminatorOf {
            function: clause.function,
            env,
            after: then.len() as u32 - 1 + left,
            args,
            proposed: false,
            unsure: Vec::new(),
            holds_no_more: false,
            recurses_on: Vec::new(),
        };
        Entered {
            clause,
            own,
            sort,
            rebuilt: rebuilt.iter().chain(&then).copied().collect(),
            hangs,
            memo,
        }
    })
}

/// Whether, in the call of `function` at `args` ([`EliminatorOf::args`]), something is taken from the environment whose type, by the function's type or a
/// constructor's fields, mentions an earlier argument or field that is rebuilt from the stuck value. Such a call can be ill typed: `wf k p` with
/// `p : Tf (suc k)`. Also `true` where the types cannot be told.
fn a_type_hangs_on_what_is_rebuilt(
    globals: &dyn Source,
    function: DefId,
    args: &[ArgumentFrom],
) -> bool {
    let ts = globals.terms();
    // of the terms in a row, each with its type beneath those before it: whether one with a part from the environment has a type that mentions one that is rebuilt
    let hangs = |row: &[(bool, bool)], types: &[TmId]| {
        (0..row.len()).any(|k| {
            let earlier = |j: usize| antt_text::print::occurs(ts, types[k], (k - 1 - j) as u32);
            row[k].1 && (0..k).any(|j| row[j].0 && earlier(j))
        })
    };
    // for each term on the stack: whether a part of it is rebuilt, and whether a part of it is taken from the environment
    let mut stack: Vec<(bool, bool)> = Vec::new();
    for from in args {
        let term = match *from {
            ArgumentFrom::Env(_) => (false, true),
            ArgumentFrom::StuckOn | ArgumentFrom::After(_) => (true, false),
            ArgumentFrom::Con(c, n) => {
                let fields = stack.split_off(stack.len() - n as usize);
                let Some(data) = globals.data(c.data) else {
                    return true;
                };
                let declared = data.cons[c.con as usize].fields;
                let types: Vec<TmId> = (0..n as usize).map(|k| ts.field(declared, k).1).collect();
                if hangs(&fields, &types) {
                    return true;
                }
                (
                    fields.iter().any(|field| field.0),
                    fields.iter().any(|field| field.1),
                )
            }
        };
        stack.push(term);
    }
    let Some(mut ty) = globals.def(function).map(|def| def.ty) else {
        return true;
    };
    // (a sealed constant has the type `A [ψ ↦ u]`)
    ty = unsealed(ts, ty);
    let mut types = Vec::new();
    for _ in &stack {
        let Tm::Pi(_, domain, rest) = ts.get(ty) else {
            return true;
        };
        types.push(domain);
        ty = rest;
    }
    hangs(&stack, &types)
}

/// A value that the evaluator hands round while it computes a function's call, known by a number: an argument of the call, a field that a case binds, or anything else. A binder that is
/// bound to a variable holds the thing that the variable holds.
type Thing = u32;

/// One of the steps by which the arguments of a function's call are made of things, as in [`EliminatorOf::args`].
#[derive(Clone, Copy)]
enum Made {
    Of(Thing),
    Con(antt_terms::syntax::ConRef, u32),
}

/// What a binder holds, or what a part of a function's body is applied to.
#[derive(Clone, Copy)]
struct Held {
    thing: Thing,
    /// It is the very value that the thing was at first: an argument as the function was called with it, a field as its case bound it. Not so once a hypothesis or a memo can have given it anew.
    as_at_first: bool,
    /// of a `let`'s binder: the term that it is bound to, and how many binders that stands beneath
    bound_to: Option<(TmId, usize)>,
}

/// What a part of a function's body is applied to, or which component of it is taken.
#[derive(Clone, Copy)]
enum Applied {
    /// Where it is written in the body that is being followed, if it is: the term, and how many binders that stands beneath.
    To(Held, Option<(TmId, usize)>),
    Component(Name),
}

/// Where a part of a function's body stands, for [`proposed_for`].
#[derive(Clone)]
struct Standing {
    /// what each binder holds that the part stands beneath, the outermost first: the evaluator's environment there has an entry for each
    holds: Vec<Held>,
    /// the arguments of the function's call
    call: Vec<Made>,
    /// what the part is applied to, the LAST first
    applied: Vec<Applied>,
}

impl Standing {
    /// Takes off the next `n` things that the part is applied to, the first first, each with the term that is written for it where the part stands. `None` if they are not so many, a component is
    /// taken before, or one of the first `written` of them is not written there.
    fn take(&mut self, n: usize, written: usize) -> Option<Vec<(Thing, Option<TmId>)>> {
        let (rest, depth) = (self.applied.len().checked_sub(n)?, self.holds.len());
        let taken = (self.applied[rest..].iter().rev())
            .map(|applied| match *applied {
                Applied::To(held, term) => {
                    let here = term.filter(|(_, beneath)| *beneath == depth);
                    Some((held.thing, here.map(|(t, _)| t)))
                }
                Applied::Component(_) => None,
            })
            .collect::<Option<Vec<_>>>()?;
        self.applied.truncate(rest);
        taken[..written]
            .iter()
            .all(|(_, t)| t.is_some())
            .then_some(taken)
    }

    /// All that the part is applied to, the first first, whatever components are taken in between.
    fn handed_on(&self) -> Vec<Thing> {
        (self.applied.iter().rev())
            .filter_map(|applied| match *applied {
                Applied::To(held, _) => Some(held.thing),
                Applied::Component(_) => None,
            })
            .collect()
    }

    /// Where each step of the call is found ([`EliminatorOf::args`]), seen from an eliminator that eliminates `matched` and is then applied to `after`: an argument is looked for where it was last
    /// handed on. `None` if one stands nowhere any more.
    fn found(&self, matched: Thing, after: &[Thing]) -> Option<Vec<ArgumentFrom>> {
        (self.call.iter())
            .map(|made| match *made {
                Made::Con(c, fields) => Some(ArgumentFrom::Con(c, fields)),
                Made::Of(thing) if thing == matched => Some(ArgumentFrom::StuckOn),
                Made::Of(thing) => match after.iter().position(|a| *a == thing) {
                    Some(k) => Some(ArgumentFrom::After(k as u32)),
                    None => (self.holds.iter().rposition(|held| held.thing == thing))
                        .map(|level| ArgumentFrom::Env(level as u32)),
                },
            })
            .collect()
    }

    /// An eliminator, or a `rec_below`, of the motive `motive` takes `matched` and is then applied to all that the part is applied to. A hypothesis or a memo comes back to it: it gives all of that
    /// anew, and leaves the environment as it was at the first call. Whether the call is well typed whatever is given. It is, because NO TYPE CAN MOVE:
    /// - what is eliminated is a part of the call, and its type has no index;
    /// - the motive types each argument of the call that is handed on by a type that mentions nothing of what is given anew ([`fixed_types`]), so what is given has the type of what was handed on;
    /// - no declared type, of an argument of the function or of a field of a constructor that was matched, mentions an earlier one that the call does not take as it was at first
    ///   ([`a_type_mentions_what_has_changed`]).
    ///
    /// From here on what was handed on is no longer as it was at first.
    fn comes_back_well_typed(
        &mut self,
        globals: &Globals,
        function: DefId,
        (motive, matched): (TmId, Thing),
    ) -> bool {
        let of_the_call = |call: &[Made], thing: Thing| {
            (call.iter()).any(|made| matches!(made, Made::Of(of) if *of == thing))
        };
        for applied in &mut self.applied {
            if let Applied::To(held, _) = applied {
                (held.as_at_first, held.bound_to) = (false, None);
            }
        }
        let after = self.handed_on();
        let asked: Vec<Result<bool, Name>> = (self.applied.iter().rev())
            .map(|applied| match *applied {
                Applied::To(held, _) => Ok(of_the_call(&self.call, held.thing)),
                Applied::Component(component) => Err(component),
            })
            .collect();
        let as_at_first = |thing: Thing| {
            let held = self.holds.iter().rfind(|held| held.thing == thing);
            thing != matched && !after.contains(&thing) && held.is_some_and(|h| h.as_at_first)
        };
        of_the_call(&self.call, matched)
            && fixed_types(globals, (motive, 1), &asked)
            && !a_type_mentions_what_has_changed(globals, function, &self.call, &as_at_first)
    }

    /// Goes over to a part that stands beneath the first `beneath` binders alone. What is written beneath more is written where the part does not stand.
    fn enter(&mut self, beneath: usize) {
        self.holds.truncate(beneath);
        for applied in &mut self.applied {
            if let Applied::To(_, written) = applied {
                *written = written.filter(|(_, under)| *under <= beneath);
            }
        }
    }
}

/// Of a motive `λ ī y. (z₁ : C₁) → … → (zₖ : Cₖ) → R`, where `ī y` are `binders` many: whether, for each `j` that is `asked` after (`Ok(true)`), `Cⱼ` mentions none of `ī y` and no earlier `z`. Where a component
/// is taken (`Err`), as of the tuple that the functions of a block at one data type are, the type is a record type, and it goes on with that field's type; the earlier fields count as the `z` do. (A
/// motive that antt numbered as a definition of a block is looked through, beneath the parameters that it is given.)
#[expect(
    clippy::disallowed_methods,
    clippy::disallowed_fields,
    reason = "as for `proposed_for`, whose helper it is"
)]
fn fixed_types(
    globals: &Globals,
    (mut motive, binders): (TmId, usize),
    asked: &[Result<bool, Name>],
) -> bool {
    let ts = globals.terms();
    let (head, given) = spine(ts, motive);
    if let Tm::Def(d, _) = ts.get(head)
        && is_numbered(globals, d)
        && let Some(body) = globals.def(d).and_then(|def| def.body.term())
    {
        motive = body;
        for _ in given {
            let Tm::Lam(_, under) = ts.get(motive) else {
                return false;
            };
            motive = under;
        }
    }
    let mut ty = motive;
    for _ in 0..binders {
        let Tm::Lam(_, under) = ts.get(ty) else {
            return false;
        };
        ty = under;
    }
    // how many binders of the motive's own `ty` stands beneath
    let mut own = binders as u32;
    for j in 0..asked.len() {
        match (asked[j], ts.get(ty)) {
            (Ok(asked), Tm::Pi(_, domain, rest)) => {
                if asked && (0..own).any(|binder| antt_text::print::occurs(ts, domain, binder)) {
                    return false;
                }
                (ty, own) = (rest, own + 1);
            }
            (Err(component), Tm::RecTy(fields)) => {
                let Some(k) = (0..fields.len()).find(|k| ts.field(fields, *k).0 == component)
                else {
                    return false;
                };
                (ty, own) = (ts.field(fields, k).1, own + k as u32);
            }
            // (the type of what is left is not written out)
            _ => return !asked[j..].contains(&Ok(true)),
        }
    }
    true
}

/// Whether, in the call of `function` at `call`, a declared type, of an argument by the function's type or of a field by its constructor's, mentions an earlier argument or field that is not
/// `as_at_first`. A constructor that was matched is not: the argument may have been another at first. Also `true` where the types cannot be told.
#[expect(
    clippy::disallowed_methods,
    reason = "as for `proposed_for`, whose helper it is"
)]
fn a_type_mentions_what_has_changed(
    globals: &Globals,
    function: DefId,
    call: &[Made],
    as_at_first: &dyn Fn(Thing) -> bool,
) -> bool {
    let ts = globals.terms();
    // of the terms in a row, each with its type beneath those before it
    let mentions = |row: &[bool], types: &[TmId]| {
        (0..row.len()).any(|k| {
            (0..k).any(|j| !row[j] && antt_text::print::occurs(ts, types[k], (k - 1 - j) as u32))
        })
    };
    let mut stack: Vec<bool> = Vec::new();
    for made in call {
        let stands = match *made {
            Made::Of(thing) => as_at_first(thing),
            Made::Con(c, n) => {
                let fields = stack.split_off(stack.len() - n as usize);
                let Some(data) = globals.data(c.data) else {
                    return true;
                };
                let declared = data.cons[c.con as usize].fields;
                let types: Vec<TmId> = (0..n as usize).map(|k| ts.field(declared, k).1).collect();
                if mentions(&fields, &types) {
                    return true;
                }
                false
            }
        };
        stack.push(stands);
    }
    let Some(mut ty) = globals.def(function).map(|def| def.ty) else {
        return true;
    };
    // (a sealed constant has the type `A [ψ ↦ u]`)
    ty = unsealed(ts, ty);
    let mut types = Vec::new();
    for _ in &stack {
        let Tm::Pi(_, domain, rest) = ts.get(ty) else {
            return true;
        };
        types.push(domain);
        ty = rest;
    }
    mentions(&stack, &types)
}

/// For each eliminator in the body of the function `shape`, or in a definition that antt numbered for it, where a match can stand: the call that is PROPOSED for it
/// ([`EliminatorOf::proposed`]), with the body of the λ that is its motive. `wrappers`: [`Index::wrappers`].
///
/// It follows the body as the evaluator would at a call on unknown arguments: through λs that are applied, `let`s and the variables that they bind, annotations, and components of record values;
/// through a definition that antt numbered; through a data type's `rec_below` into the step that it is handed; and into each case of an eliminator, where what is eliminated becomes the case's constructor at new
/// fields. An argument of the call is then looked for where it was last handed on: it is what the eliminator eliminates, or is applied to, or stands in the innermost binder that holds it.
///
/// NOTHING IS ARGUED HERE OF WHAT A CALL COMPUTES TO, and a proposal may be false: a case may mention an entry of the environment that a hypothesis or a memo has left as it was at the first call, a
/// memo may be another function's. Read-back shows a proposed call only if the evaluator finds that it computes to the stuck value.
///
/// THAT THE CALL IS WELL TYPED is seen to here, and that cannot be left to the evaluator. A call can compute to the stuck value and be ill typed, so that its print is not read back:
/// `f n x m = elim n [ zero ↦ elim m [ … ] | suc (k → h) ↦ h ]` with `x : T n` comes to `f 0 x m` with `x : T 1`. And the evaluator is run on the call before anything is compared: it stops antt
/// where a value of one type meets the eliminator of another. So a call is proposed only where no type can move ([`Standing::comes_back_well_typed`], asked at each eliminator and each
/// `rec_below` on the way), and where one can, nothing is proposed from there on inward. That leaves out every indexed type, and every function with an argument whose type mentions an
/// argument that its body matches on or hands on to an eliminator or a `rec_below` (a compiled match hands on whatever stands after what it matches on, and whatever a recursive call varies).
///
/// No call is proposed for an eliminator of which a component is taken.
#[expect(
    clippy::disallowed_methods,
    clippy::disallowed_fields,
    reason = "as for `Index::extend`, whose helper it is: an answer that goes by the function's body lists it, and the task has itself unfolded what antt numbered for the function"
)]
fn proposed_for(
    globals: &Globals,
