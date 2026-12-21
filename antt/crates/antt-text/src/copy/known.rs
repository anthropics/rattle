// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The types of the parts of a term that is being copied, as far as the declared types tell them.
//!
//! antt reads some forms by the type that it holds them against, and a kernel term states few types. So the walk follows the types beside the term, as a
//! bidirectional checker does. Only heads are computed ([`Walk::shape`]), by the kernel's own rules: a λ that is applied, a variable for which a term was put in or
//! that a `let` of the term binds, a `let`, a definition that unfolds, a V type at an end of its dimension, a path at dimensions that make a face of its type true,
//! a system at a face that holds, a field of what comes to a record literal or a tuple, an eliminator at a constructor or a native literal.
//! Whatever else stands at a head is stuck, and the type counts as not known. So of a well-typed term an answer may be missing, and is never wrong.

use super::{Names, Part, Referent, TypeHead, Walk};
use antt_terms::syntax::{ConRef, DefId, Fields, Ix, LitId, Name, RecordId, SortRef, Tm, TmId};

/// What stands for the free variables of a term, the innermost first: the index, plus one, of its first cell in [`Walk::put_in`], and 0 for the empty list. A
/// variable past the end belongs to the context in which the term was met. Which binder of that context it is, is known if the list says how many were
/// open there ([`PutIn::Met`]); past the end of the empty list nothing is known of it. (An index and not an `Rc`: a list can be as long as
/// the term is deep, and dropping a linked list recurses that deep, where running out of stack can't be reported.)
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub(super) struct Env(u32);

/// What the head of a type is eliminated by, while that head is computed ([`Walk::shape`]).
#[derive(Clone, Copy)]
enum Frame {
    /// it is applied to an argument or a dimension: what that is, if it is known
    To(Option<Closed>),
    /// this field of it is taken
    Field(Name),
}

/// A cell of such a list.
#[derive(Clone, Copy)]
pub(super) enum PutIn {
    /// what stands for the variable, if that is known, and the list for the variables further out
    For { what: Option<Closed>, rest: Env },
    /// The list ends here. The term was met under `open` names ([`Walk::met`]), so its next variable is the binder at the position `open - 1`.
    Met { open: usize },
}

/// What a variable of a term is, under an [`Env`].
enum Variable {
    /// this was put in for it
    Is(Closed),
    /// the binder at this position among the names
    At(usize),
}

/// A term with what stands for its free variables.
#[derive(Clone, Copy, Debug)]
pub(super) struct Closed(pub(super) TmId, pub(super) Env);

impl Closed {
    /// `t` with nothing known of its variables. (A part of the term that is being copied says
    /// where it was met: [`Walk::met`].)
    pub(super) fn with_nothing_known(t: TmId) -> Closed {
        Closed(t, Env::default())
    }
}

/// A type, as far as it is known.
#[derive(Clone, Copy, Debug)]
pub(super) enum Known {
    Whole(Closed),
    /// all that a caller knows of the type of a variable of the scope ([`super::Variables::record`])
    Headed(TypeHead),
}

/// A type whose head has been computed ([`Walk::shape`]), or the constructor or the literal that an eliminator's scrutinee comes to.
pub(super) enum Shape {
    /// `(x : A) → B`: `x`, `A`, and `B`, in which the variable 0 is `x`
    Pi(Name, Closed, Closed),
    /// an instance of a declared record, at these parameters, as far as they are known
    Record(RecordId, Vec<Option<Closed>>),
    /// a record type that is written out in place, such as a tuple's: field `k` stands under the fields before it
    Fields(Fields, Env),
    /// an instance of a data type, at these parameters and then these indices
    Data(SortRef, Vec<Option<Closed>>),
    /// an extension type: what stands under its first dimension, which is the variable 0 there
    Ext(Closed),
    /// no type: a point constructor at these fields, which is what an eliminator on the way asks for
    Con(ConRef, Vec<Option<Closed>>),
    /// no type: a native extension's literal, which stands for a constructor's term ([`Walk::peeled`])
    Literal(LitId),
}

/// How many steps [`Walk::shape`] takes before it gives up, which bounds what a print costs. A type that needs more counts as not known.
const STEPS: usize = 256;

impl Walk<'_, '_> {
    /// `env` with `what` for one more variable, the innermost.
    fn with(&self, env: Env, what: Option<Closed>) -> Env {
        let mut cells = self.put_in.borrow_mut();
        cells.push(PutIn::For { what, rest: env });
        Env(cells.len() as u32)
    }

    /// The list for a term that is met under `open` names, with nothing put in. (One cell serves every term that is met at one depth in a row.)
    pub(super) fn met_under(&self, open: usize) -> Env {
        if let (at, env) = self.last_met.get()
            && at == open
            && env != Env::default()
        {
            return env;
        }
        let mut cells = self.put_in.borrow_mut();
        cells.push(PutIn::Met { open });
        let env = Env(cells.len() as u32);
        self.last_met.set((open, env));
        env
    }

    /// `t`, a part of the term that is being copied, which stands under `names`. It is asked about only while the binders that are open now stay open.
    pub(super) fn met(&self, names: &Names, t: TmId) -> Closed {
        Closed(t, self.met_under(names.len()))
    }

    /// `body`, which stands under `names`, the last of which is a dimension, taken at `end` of that dimension (`Tm::I0` or `Tm::I1`).
    pub(super) fn at_an_end(&self, names: &Names, body: TmId, end: Tm) -> Known {
        let outside = self.met_under(names.len() - 1);
        let end = Closed::with_nothing_known(self.ts.add(end));
        Known::Whole(Closed(body, self.with(outside, Some(end))))
    }

    /// The type line `line`, which stands under `names`, at the dimension `r`, which stands there too. `None` if it is no binder.
    pub(super) fn line_at(&self, names: &Names, line: TmId, r: TmId) -> Option<Known> {
        self.line_in(self.met_under(names.len()), line, r)
    }

    /// [`Self::line_at`] for a line and a dimension under `env`.
    fn line_in(&self, env: Env, line: TmId, r: TmId) -> Option<Known> {
        let Tm::Bind(_, body) = self.ts.get(line) else {
            return None;
        };
        let at_r = self.with(env, Some(Closed(r, env)));
        Some(Known::Whole(Closed(body, at_r)))
    }

    /// `env` with each of `what` in turn, the last of them the innermost.
    fn with_all(&self, env: Env, what: impl IntoIterator<Item = Option<Closed>>) -> Env {
        what.into_iter().fold(env, |env, what| self.with(env, what))
    }

    /// What the variable `i` is under `env`, if anything is known of it.
    fn variable(&self, mut env: Env, mut i: u32) -> Option<Variable> {
        let cells = self.put_in.borrow();
        loop {
            match *cells.get(env.0.checked_sub(1)? as usize)? {
                PutIn::For { what, .. } if i == 0 => return what.map(Variable::Is),
                PutIn::For { rest, .. } => (env, i) = (rest, i - 1),
                PutIn::Met { open } => return open.checked_sub(1 + i as usize).map(Variable::At),
            }
        }
    }

    /// Whether `ty`, the type of a value of the constructor `c`, has for its first levels and parameters those of the blocks that declare it and that the place lies in. `None`: it is not known.
    pub(super) fn at_the_blocks(&self, ty: Option<Known>, c: ConRef) -> Option<bool> {
        let Shape::Data(sort, given) = self.shape(ty?)? else {
            return None;
        };
        let (levels, variables) = self.of.silent.as_ref()?(Referent::Sort(sort));
        let own = |(k, mut it): (usize, Option<Closed>)| loop {
            let Closed(t, env) = it?;
            let Tm::Var(i) = self.ts.get(t) else {
                return Some(false);
            };
            match self.variable(env, i.0)? {
                Variable::Is(what) => it = Some(what),
                Variable::At(position) => return Some(position == self.floor + k),
            }
        };
        let level = |j: u32| {
            let given = self.ts.level_arg(self.levels_met.get()?, j as usize);
            Some(given == super::own_level(&self.of.level_bounds, j))
        };
        let given = given.into_iter().take(variables as usize).enumerate();
        let all = Vec::from_iter(given.map(own).chain((0..levels).map(level)));
        match sort.data == c.data && !all.contains(&Some(false)) {
            true => (!all.contains(&None)).then_some(true),
            false => Some(false),
        }
    }

    /// Whether a term under `env` is a part of what is being copied or of its context, so that its levels are the place's.
    fn was_met(&self, mut env: Env) -> bool {
        let cells = self.put_in.borrow();
        while let Some(cell) = env.0.checked_sub(1).map(|at| cells[at as usize]) {
            match cell {
                PutIn::For { rest, .. } => env = rest,
                PutIn::Met { .. } => return true,
            }
        }
        false
    }

    /// What stands for the variable `i` under `env`: what was put in for it, or the value of the `let` of the term that binds it ([`Walk::defined`]).
    fn put_in_for(&self, env: Env, i: u32) -> Option<Closed> {
        match self.variable(env, i)? {
            Variable::Is(what) => Some(what),
            Variable::At(position) => self.defined_at(position),
        }
    }

    /// The value of the binder at `position`, if that is an open `let` of the term.
    fn defined_at(&self, position: usize) -> Option<Closed> {
        let k = (self.defined).binary_search_by_key(&position, |(at, _)| *at);
        k.ok().map(|k| self.defined[k].1)
    }

    /// Which end of the interval the dimension `r` is, if it is one, in itself or under the faces around the walk ([`Walk::at_ends`]): `false` for 0.
    fn end(&self, Closed(mut r, mut env): Closed) -> Option<bool> {
        loop {
            match self.ts.get(r) {
                Tm::I0 => return Some(false),
                Tm::I1 => return Some(true),
                Tm::Var(i) => match self.variable(env, i.0)? {
                    Variable::Is(what) => Closed(r, env) = what,
                    // (the innermost face that speaks of it: under a true face no two disagree)
                    Variable::At(position) => {
                        let set = self.at_ends.iter().rev().find(|(at, _)| *at == position);
                        return set.map(|(_, end)| *end);
                    }
                },
                _ => return None,
            }
        }
    }

    /// Whether the cofibration `phi` is seen to hold, by its `∧`s and `∨`s: a `⊤` holds, and an equation between two dimensions that are the same end. Of whatever else stands in
    /// it nothing is seen. (No recursion: a formula can be as deep as a text is long. And it can be a graph.)
    fn holds(&self, Closed(phi, env): Closed) -> bool {
        enum Next {
            Look(TmId),
            Join(TmId),
        }
        let (mut next, mut seen) = (vec![Next::Look(phi)], Vec::new());
        let mut known = crate::hashed::Map::<TmId, bool>::default();
        while let Some(step) = next.pop() {
            let holds = match step {
                Next::Look(p) => match self.ts.get(p) {
                    _ if let Some(&it) = known.get(&p) => it,
                    Tm::CofAnd(a, b) | Tm::CofOr(a, b) => {
                        next.extend([Next::Join(p), Next::Look(a), Next::Look(b)]);
                        continue;
                    }
                    Tm::CofTop => true,
                    Tm::CofEq(r, s) => {
                        let ends = (self.end(Closed(r, env)), self.end(Closed(s, env)));
                        matches!(ends, (Some(r), Some(s)) if r == s)
                    }
                    _ => false,
                },
                // (both are taken off, whatever the first says)
                Next::Join(whole) => {
                    let (p, q) = (seen.pop() == Some(true), seen.pop() == Some(true));
                    let it = match self.ts.get(whole) {
                        Tm::CofAnd(..) => p && q,
                        _ => p || q,
                    };
                    known.insert(whole, it);
                    it
                }
            };
            seen.push(holds);
        }
        seen.pop() == Some(true)
    }

    /// A stuck term of the type `ty` is applied to `args` and projected by them, the first of them last. If, on the way along them, the dimensions that a path is applied to make a face of its
    /// type's boundary true, the whole computes to what stands at that face, applied to the arguments that `args` then still holds. Nothing is looked
    /// at unless an argument is an end of the interval: an equation is seen to hold only between two ends.
    fn at_a_face(
        &self,
        ty: impl FnOnce() -> Option<Known>,
        args: &mut Vec<Frame>,
        steps: &mut usize,
    ) -> Option<Closed> {
        let ts = self.ts;
        let an_end = |frame: &Frame| matches!(frame, Frame::To(Some(u)) if self.end(*u).is_some());
        if !args.iter().any(an_end) {
            return None;
        }
        let mut ty = ty()?;
        while let Some(frame) = args.pop() {
            let u = match frame {
                Frame::To(u) => u,
                // (a field of a stuck value has the type that the value's type gives it; of the fields before it nothing is known here)
                Frame::Field(f) => {
                    ty = self.field_within(ty, f, &|_| None, steps)?.0;
                    continue;
                }
            };
            let (b, env) = match self.shape_within(ty, steps)? {
                Shape::Pi(_, _, Closed(b, env)) => (b, self.with(env, u)),
                Shape::Ext(Closed(mut b, mut env)) => {
                    env = self.with(env, u);
                    while let Tm::Ext(_, inner) = ts.get(b) {
                        let Frame::To(u) = args.pop()? else {
                            return None;
                        };
                        (b, env) = (inner, self.with(env, u));
                    }
                    let Tm::ExtBody(a, boundary) = ts.get(b) else {
                        return None;
                    };
                    if let Tm::Sys(faces) = ts.get(boundary) {
                        let faces = ts.arg_vec(faces);
                        let holds = |face: &&[TmId; 2]| self.holds(Closed(face[0], env));
                        if let Some(face) = faces.as_chunks::<2>().0.iter().find(holds) {
                            return Some(Closed(face[1], env));
                        }
                    }
                    (a, env)
                }
                _ => return None,
            };
            ty = Known::Whole(Closed(b, env));
        }
        None
    }

    /// The type `ty` with its head computed, if it comes to one of [`Shape`]'s forms. A definition is seen through if it unfolds everywhere
    /// ([`super::Copier::reading_definitions`]), or the caller sees through seals ([`super::Copier::seeing_through_seals`]). A
    /// subtype `A [ φ ↦ u ]` counts as its `A`: antt puts `in_s` and `out_s` in itself. Never inlined: [`Walk::go`]'s frame is paid once for each level of a term.
    #[inline(never)]
    pub(super) fn shape(&self, ty: Known) -> Option<Shape> {
        self.shape_within(ty, &mut { STEPS })
    }

    /// [`Self::shape`] in at most `steps` steps, which it counts down. The types that it asks for on the way are computed within the same steps ([`Self::at_a_face`]), each after a step
    /// of this one's, and so is an eliminator's scrutinee: so this function and that one call themselves and each other no deeper than [`STEPS`].
    fn shape_within(&self, ty: Known, steps: &mut usize) -> Option<Shape> {
        let ts = self.ts;
        let body = |d| {
            (self.of.definitions.as_ref()?)(d, Part::Body)
                .or_else(|| (self.of.behind_seals.as_ref()?)(d))
        };
        // (the arguments of a type former, the first of them first)
        let given = |args: Vec<Frame>| {
            let arguments = args.into_iter().rev().map(|frame| match frame {
                Frame::To(u) => Some(u),
                Frame::Field(_) => None,
            });
            arguments.collect::<Option<Vec<_>>>()
        };
        // (what the head is applied to and projected by, the first of them last)
        let (Closed(mut tm, mut env), mut args) = match ty {
            Known::Whole(ty) => (ty, Vec::new()),
            Known::Headed(TypeHead::Record(record)) => {
                let parameters = self.of.items.record(record)?.nparams();
                return Some(Shape::Record(record, vec![None; parameters]));
            }
            Known::Headed(TypeHead::Definition(d, given)) => {
                let body = Closed::with_nothing_known(body(d)?);
                (body, vec![Frame::To(None); given])
            }
            Known::Headed(TypeHead::Whole(ty, over)) if self.floor + over <= self.given => {
                (Closed(ty, self.met_under(self.floor + over)), Vec::new())
            }
            // (a term under fewer of the scope's variables has binders of its own at those positions)
            Known::Headed(TypeHead::Whole(ty, _)) => (Closed::with_nothing_known(ty), Vec::new()),
        };
        while let Some(left) = steps.checked_sub(1) {
            *steps = left;
            // (The arguments cost no step: there are no more of them than the term has nodes. A variable is looked up here, where it is put in: else the parameter
            // of a list's type would stand one look-up further off at each element.)
            while let Tm::App(f, u) = ts.get(tm) {
                args.push(Frame::To(match ts.get(u) {
                    Tm::Var(i) => self.put_in_for(env, i.0).or(Some(Closed(u, env))),
                    _ => Some(Closed(u, env)),
                }));
                tm = f;
            }
            match ts.get(tm) {
                Tm::Lam(_, b)
                | Tm::ILam(_, b)
                | Tm::CLam(_, b)
                | Tm::LamP(_, b)
                | Tm::ExtLam(_, b)
                    if matches!(args.last(), Some(Frame::To(_))) =>
                {
                    let Some(Frame::To(u)) = args.pop() else {
                        return None;
                    };
                    env = self.with(env, u);
                    tm = b;
                }
                Tm::Var(i) => {
                    Closed(tm, env) = match self.variable(env, i.0)? {
                        Variable::Is(what) => what,
                        Variable::At(position) => match self.defined_at(position) {
                            Some(value) => value,
                            None => {
                                let ty = || self.type_of_the_binder_at(position);
                                self.at_a_face(ty, &mut args, steps)?
                            }
                        },
                    }
                }
                Tm::Def(d, _) => {
                    Closed(tm, env) = match body(d) {
                        Some(body) => Closed::with_nothing_known(body),
                        None => {
                            let declared =
                                || (self.of.definitions.as_ref()?)(d, Part::DeclaredType);
                            let ty = || Some(Known::Whole(Closed::with_nothing_known(declared()?)));
                            self.at_a_face(ty, &mut args, steps)?
                        }
                    };
                }
                Tm::Let(_, _, value, b) => {
                    env = self.with(env, Some(Closed(value, env)));
                    tm = b;
                }
                // (`in_s` and `out_s` move a value into a subtype and out of it, and a subtype counts as its base)
                Tm::The(_, u) | Tm::InS(u) | Tm::OutS(u) => tm = u,
                // (a coercion or a composition is stuck here; at a face of its type it is what stands there)
                Tm::Coe(..) | Tm::HCom(_) => {
                    let stuck = Closed(tm, env);
                    let ty = || self.type_at_the_base(stuck);
                    Closed(tm, env) = self.at_a_face(ty, &mut args, steps)?;
                }
                // (the dimensions are arguments like the others, the first of them last)
                Tm::ExtApp(run) => {
                    let (path, dimensions) = ts.ext_app_parts(run);
                    let dimensions = dimensions.into_iter().rev();
                    args.extend(dimensions.map(|r| Frame::To(Some(Closed(r, env)))));
                    tm = path;
                }
                Tm::V(r, a, b, _) if args.is_empty() => {
                    tm = match self.end(Closed(r, env))? {
                        false => a,
                        true => b,
                    }
                }
                // (what the kernel keeps at a face that is a disjunction: it is whatever stands at a face that holds)
                Tm::Sys(faces) => {
                    let faces = ts.arg_vec(faces);
                    let holds = |face: &&[TmId; 2]| self.holds(Closed(face[0], env));
                    tm = faces.as_chunks::<2>().0.iter().find(holds)?[1];
                }
                // (a field of a value that comes to a record literal or a tuple: `d.T` where `d` is a `let` of one, a definition that unfolds to one, or itself such a field)
                Tm::Proj(whole, f) => {
                    args.push(Frame::Field(f));
                    tm = whole;
                }
                Tm::Rec(fields) => {
                    let Some(Frame::Field(f)) = args.pop() else {
                        return None;
                    };
                    let k = (0..fields.len()).find(|k| ts.field(fields, *k).0 == f)?;
                    tm = ts.field(fields, k).1;
                }
                Tm::SubTy(a, _, _) | Tm::ExtBody(a, _) if args.is_empty() => tm = a,
                Tm::Pi(x, a, b) if args.is_empty() => {
                    return Some(Shape::Pi(x, Closed(a, env), Closed(b, env)));
                }
                Tm::RecTy(fields) if args.is_empty() => return Some(Shape::Fields(fields, env)),
                Tm::Ext(_, b) if args.is_empty() => return Some(Shape::Ext(Closed(b, env))),
                Tm::RecordTy(record, _) => return Some(Shape::Record(record, given(args)?)),
                Tm::DataTy(sort, levels) => {
                    (self.levels_met).set(self.was_met(env).then_some(levels));
