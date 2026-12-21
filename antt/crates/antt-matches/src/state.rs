// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The state (section 3): `Γ ; Δ ⊢ G` with a label.
//!
//! Γ is everything bound outside the declaration (3.2). It is the implementation's context, and
//! nothing of it stands here: no rule solves, opens or binds again a variable of Γ. Δ is the
//! ordered list of what the declaration itself has bound (3.3), **in the order in which the emitted
//! term binds** (3.9, (iv), which has one exception). Every type, side and present value is held as a value (2.1).
//!
//! A [`State`] goes by value down the recursion: a node hands each of its cases a clone.

use std::cell::{Cell, RefCell};
use std::rc::Rc;

use crate::judge::{self, Formed};
use crate::sem::{
    Ask, Asked, Bound, ConDecl, Declared, Dom, FaceKind, FieldRests, FieldSet, Hint, Place,
    Premise, Rho, Rule, SegEntry, Segment, Sem, SortOf, Subject, Typed, Types,
};
use crate::stop::{Asking, finish, settle};
use crate::text::{CallId, Form, Function, Kids, Labels, Pat, PatPlace, PatStep, Plicity};
use crate::why::{
    ClauseAt, EntryKind, Failed, FailedOf, Fault, Hypothesis, HypothesisOf, Invariant, Made,
    Undesigned, Why, WhyEntry,
};

/// A slot (3.5): a position of the written patterns. It is a row of the [`Label`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Slot(pub u32);

/// A node of the tree, in the order in which the path from the root made them.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct NodeId(pub u32);

// ---------------------------------------------------------------------------------------------
// 3.3: entries
// ---------------------------------------------------------------------------------------------

/// An entry of Δ (3.3). There is no entry with a value: a solved variable leaves (7.9).
pub enum Entry<T: Types> {
    /// `x : A`.
    Variable(Variable<T>),
    /// `(ī ; φₖ ↦ nₖ)`.
    Cube(Cube<T>),
}

impl<T: Types> Clone for Entry<T> {
    fn clone(&self) -> Self {
        match self {
            Entry::Variable(v) => Entry::Variable(v.clone()),
            Entry::Cube(c) => Entry::Cube(c.clone()),
        }
    }
}

impl<T: Types> Entry<T> {
    /// By what the entry is named in this crate: a variable by itself, a cube by its first
    /// dimension.
    pub fn key(&self) -> T::Var {
        match self {
            Entry::Variable(v) => v.bound.var,
            Entry::Cube(c) => c.dims[0].0,
        }
    }

    /// Every binder of the entry: the variable's, or each dimension of the cube.
    pub fn binders(&self) -> Vec<T::Var> {
        match self {
            Entry::Variable(v) => vec![v.bound.var],
            Entry::Cube(c) => c.dims.iter().map(|d| d.0).collect(),
        }
    }

    /// Of Δᵍ (15.4): its number in the order in which 3.8's rider brought the entries in, from 0.
    pub fn brought_in(&self) -> Option<u32> {
        match self {
            Entry::Variable(v) => match v.role {
                Role::BroughtIn(nth) => Some(nth),
                _ => None,
            },
            Entry::Cube(c) => c.brought_in,
        }
    }

    /// Whether the entry binds `x`: as its variable, or as one of its dimensions.
    pub fn binds(&self, x: T::Var) -> bool {
        match self {
            Entry::Variable(v) => v.bound.var == x,
            Entry::Cube(c) => c.dims.iter().any(|d| d.0 == x),
        }
    }

    /// The variable, if it is one.
    pub fn as_variable(&self) -> Option<&Variable<T>> {
        match self {
            Entry::Variable(v) => Some(v),
            Entry::Cube(_) => None,
        }
    }

    /// The cube, if it is one.
    pub fn as_cube(&self) -> Option<&Cube<T>> {
        match self {
            Entry::Variable(_) => None,
            Entry::Cube(c) => Some(c),
        }
    }

    /// The entry as a [`Segment`] lists it.
    pub fn in_a_segment(&self) -> SegEntry<T> {
        match self {
            Entry::Variable(v) => SegEntry::Variable(v.bound),
            Entry::Cube(c) => SegEntry::Cube(c.dims.clone()),
        }
    }
}

/// A variable of Δ (3.3).
pub struct Variable<T: Types> {
    /// The binder as the emitted term now has it. An entry that is bound again gets a new one, and
    /// is still itself (4.2, 7.9).
    pub bound: Bound<T>,
    /// The sort of its type (15.1). No substitution changes it, so it is asked once.
    pub sort: SortOf<T::Lv>,
    /// What it is. An entry that is bound again keeps its role (7.9).
    pub role: Role<T>,
    /// The pattern place at which it stands, if it stands at one (11.1).
    pub place: Option<PatPlace<T>>,
}
clone_struct!(Variable {
    bound,
    sort,
    role,
    place
});

/// What a variable of Δ is (3.3, 3.7).
pub enum Role<T: Types> {
    /// A binder of the declared telescope (3.8); and a field of a case whose equations are done: "in
    /// the subtree beneath the case they are variables like any other" (3.7).
    /// [`crate::unify::equations`] resets the roles at *yes*.
    Argument,
    /// Of Δᵍ: a binder that 3.8's rider brought in from a pretype goal (15.4). No pattern, no slot. With
    /// its NUMBER in the order of the bringing in, from 0, cubes counted too ([`Cube::brought_in`]); an
    /// entry that is bound again keeps it. A split puts what stays of Δ₂ before what it binds again, so
    /// Δ's present order is not that order, and "the type that was left, Π Δᵍ. G" (15.4) goes by the number.
    BroughtIn(u32),
    /// A field of the case in hand, or a component of one, which is a field in its field's stead
    /// (3.7). It is unsolved: a solved field has left. **Whether a variable is a field "of this case"
    /// is read from [`CaseInHand::fields`] alone;** the role is there for a reader and for a refusal.
    Field {
        /// Its position among the constructor's declared fields.
        position: usize,
        /// The path from the field to this component; empty for the field itself.
        path: Vec<T::Field>,
    },
    /// A hypothesis `h_z` of an `ind` node (11.6). It is no field.
    Hypothesis {
        /// The node.
        node: NodeId,
        /// The position of its field z among the constructor's declared fields.
        field: usize,
    },
    /// A `Below` argument H of a `rec` node (11.7).
    Below {
        /// The node.
        node: NodeId,
    },
    /// A component of an opened variable whose role does not pass to its components (8.1, 8.2).
    Component,
    /// An equation (3.6).
    Equation(Box<Equation<T>>),
    /// A copy of an entry of a node's reach, of Σ° (11.5), or a component of one, which is a copy
    /// of that reach (3.7).
    Copy {
        /// The node.
        node: NodeId,
    },
    /// An index variable ȳₖ of a `rec` node (11.7), or a component of one.
    Index {
        /// The node.
        node: NodeId,
        /// k, from 0.
        position: usize,
    },
}

impl<T: Types> Clone for Role<T> {
    fn clone(&self) -> Self {
        match self {
            Role::Argument => Role::Argument,
            Role::BroughtIn(nth) => Role::BroughtIn(*nth),
            Role::Field { position, path } => Role::Field {
                position: *position,
                path: path.clone(),
            },
            Role::Hypothesis { node, field } => Role::Hypothesis {
                node: *node,
                field: *field,
            },
            Role::Below { node } => Role::Below { node: *node },
            Role::Component => Role::Component,
            Role::Equation(e) => Role::Equation(e.clone()),
            Role::Copy { node } => Role::Copy { node: *node },
            Role::Index { node, position } => Role::Index {
                node: *node,
                position: *position,
            },
        }
    }
}

/// A cube (3.3, 14.1): one or more dimensions, with, for each face, the value that the tree must
/// have there. A dimension argument is a cube with no face.
pub struct Cube<T: Types> {
    /// ī: each dimension's binder, and itself as a value. Never empty.
    pub dims: Vec<(T::Var, T::V)>,
    /// The faces.
    pub faces: Vec<Face<T>>,
    /// Where it came from.
    pub origin: CubeOrigin<T>,
    /// Whether it is a copy, and which rule bound it again last (14.3, 14.5).
    pub copied_by: Option<Asked>,
    /// The pattern place of each dimension, where it stands at one (11.1).
    pub places: Vec<Option<PatPlace<T>>>,
    /// Of Δᵍ: its number in the order of the bringing in ([`Role::BroughtIn`]); a copy keeps it. None at
    /// every other cube.
    pub brought_in: Option<u32>,
}
clone_struct!(Cube {
    dims,
    faces,
    origin,
    copied_by,
    places,
    brought_in
});

/// A face of a cube, with the value there.
pub struct Face<T: Types> {
    /// φₖ: a cofibration in the cube's dimensions, 0 and 1 alone.
    pub face: T::Cof,
    /// nₖ : G, under φₖ, over all of Δ. **It is held applied** (3.3): whatever a rule does to the
    /// goal, it does to this.
    pub value: T::V,
    /// Its kind, fixed when the cube is made (14.1).
    pub kind: FaceKind<T>,
}
copy_type!(Face);

impl<T: Types> Face<T> {
    /// nₖ becomes `f` of it, computed under φₖ, since nₖ is typed there alone. Where φₖ cannot hold nothing reads nₖ, and it stays.
    pub(crate) fn change<S: Sem<T = T>>(
        &mut self,
        s: &mut S,
        f: impl FnOnce(&mut S, T::V) -> Ask<T::V>,
    ) -> Ask<()> {
        let Face { face, value, .. } = *self;
        self.value = s.scope(|s| match s.assume(face)? {
            true => f(s, value),
            false => Ok(value),
        })?;
        Ok(())
    }

    /// φₖ and nₖ under `rho`.
    pub(crate) fn through<S: Sem<T = T>>(&mut self, s: &mut S, rho: &Rho<T>) -> Ask<()> {
        let new = s.under_face(self.face, rho)?;
        self.value = s.under_at_a_face(self.value, (self.face, new), rho)?;
        self.face = new;
        Ok(())
    }
}

/// The three origins of a cube (14.1).
pub enum CubeOrigin<T: Types> {
    /// (a) A path constructor's case (14.2).
    Constructor(T::Con),
    /// (b) A goal whose head form is an extension type, where the clauses write patterns for ī.
    Goal,
    /// (c) A dimension argument of the declared telescope.
    Argument,
}
copy_type!(CubeOrigin);

// ---------------------------------------------------------------------------------------------
// 3.6: equations and target places
// ---------------------------------------------------------------------------------------------

/// What the state keeps of an equation `q : Id T v u` beside its entry's type (3.6).
pub struct Equation<T: Types> {
    /// T. It is homogeneous by the time that the equation comes in hand (7.0).
    pub ty: T::V,
    /// v, *the target's side*, typed at its own side.
    pub target: Typed<T::V>,
    /// u, *the scrutinee's side*, typed at its own side.
    pub scrutinee: Typed<T::V>,
    /// The place of v. An equation that a recursion node puts has none.
    pub place: Option<TargetPlace<T>>,
    /// ℓ, where `T : Type ℓ`: `Id` and J carry it (9.5).
    pub level: T::Lv,
    /// At 7.2's q₂ where three fields or more were left: the record's own fields that q₂ has still to
    /// read, f₂ on. q₂ stands at L, "the × type", whose own fields are others and answer to these by
    /// position; it keeps q's place, and the next part's place is q's followed by the first of
    /// these. Likewise at 7.3's equation between two free fields or more. Empty at every other equation.
    pub later_fields: Vec<TargetStep<T>>,
    /// The index position that it descends from, from 0.
    pub index: usize,
    /// The split or the recursion node that put it, or whose equation it is a part of.
    pub put_by: NodeId,
}
clone_struct!(Equation {
    ty,
    level,
    target,
    scrutinee,
    place,
    later_fields,
    index,
    put_by
});

/// An equation with its binder: what a step has in hand (7.0, 19.3).
pub struct EquationAt<T: Types> {
    /// q, at its emitted type.
    pub q: Bound<T>,
    /// The two sides, T and the place.
    pub equation: Equation<T>,
}
clone_struct!(EquationAt { q, equation });

/// A target place of a constructor (3.6): an index position followed by a path of steps.
pub struct TargetPlace<T: Types> {
    /// The index position. **From 0** here, where 3.6 counts from 1.
    pub index: usize,
    /// The path.
    pub path: TargetPath<T>,
}
clone_struct!(TargetPlace { index, path });

/// The path of a target place. A place shares with the places beneath it what they have in common: each Heads or Record
/// step gives its parts' equations the place one step longer (7.2, 7.7), and every step's record keeps its equation. So a
/// chain of n such steps holds n nodes, where a separate list for each path would hold the square of that.
pub struct TargetPath<T: Types> {
    last: Option<Rc<TargetPathNode<T>>>,
    len: usize,
}
clone_struct!(TargetPath { last, len });

struct TargetPathNode<T: Types> {
    step: TargetStep<T>,
    before: Option<Rc<TargetPathNode<T>>>,
    /// What [`ConDecl::at_place`] found down to here, for the constructor that it was last asked of: so a place one step
    /// longer than one that has been asked about costs one step, and not the whole path again.
    walked: RefCell<Option<(T::Con, Walked<T>)>>,
}

/// How far a declared target goes along a path.
enum Walked<T: Types> {
    /// It has the whole path, and holds this there.
    Has(Place<T>),
    /// It has not: what it names at the last point of the path that it has.
    RanOut(FieldSet),
}

impl<T: Types> Clone for Walked<T> {
    fn clone(&self) -> Self {
        match self {
            Walked::Has(place) => Walked::Has(place.clone()),
            Walked::RanOut(names) => Walked::RanOut(names.clone()),
        }
    }
}

impl<T: Types> TargetPath<T> {
    /// The path of no step.
    pub fn empty() -> TargetPath<T> {
        TargetPath { last: None, len: 0 }
    }

    /// How many steps it has.
    pub fn len(&self) -> usize {
        self.len
    }

    /// Whether it has no step.
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// This path followed by a step.
    pub fn then(&self, step: TargetStep<T>) -> TargetPath<T> {
        TargetPath {
            last: Some(Rc::new(TargetPathNode {
                step,
                before: self.last.clone(),
                walked: RefCell::new(None),
            })),
            len: self.len + 1,
        }
    }

    /// This path without its last step; the empty path's is itself.
    pub fn before(&self) -> TargetPath<T> {
        match &self.last {
            Some(node) => TargetPath {
                last: node.before.clone(),
                len: self.len - 1,
            },
            None => TargetPath::empty(),
        }
    }

    /// The steps, from the index down.
    pub fn steps(&self) -> Vec<TargetStep<T>> {
        let mut steps = Vec::with_capacity(self.len);
        let mut here = &self.last;
        while let Some(node) = here {
            steps.push(node.step);
            here = &node.before;
        }
        steps.reverse();
        steps
    }
}

/// Freed by a loop: the drop glue that rustc writes would recurse once for each step of the path. A node that is freed takes
/// out what stands before it, and goes back along the path for as long as it is the last holder.
impl<T: Types> Drop for TargetPathNode<T> {
    fn drop(&mut self) {
        let mut here = self.before.take();
        while let Some(node) = here {
            here = match Rc::try_unwrap(node) {
                Ok(mut node) => node.before.take(),
                Err(_) => None,
            };
        }
    }
}

/// A step of a target place.
pub enum TargetStep<T: Types> {
    /// `(c', i)`: the i-th field of a constructor c', from 0.
    Con(T::Con, usize),
    /// `f`: a record's field.
    Field(T::Field),
}
copy_type!(TargetStep);

impl<T: Types> TargetPlace<T> {
    /// The place (k) of 5.2's q_k.
    pub fn index(index: usize) -> TargetPlace<T> {
        TargetPlace {
            index,
            path: TargetPath::empty(),
        }
    }

    /// A part's place: its parent's followed by the step (7.2, 7.7).
    pub fn then(&self, step: TargetStep<T>) -> TargetPlace<T> {
        TargetPlace {
            index: self.index,
            path: self.path.then(step),
        }
    }
}

/// What a target place holds and names, as declared ([`ConDecl::at_place`]).
pub struct Held<T: Types> {
    /// What it holds (3.6). `None`: the declared target does not have, along the path, the
    /// constructor that a step names; the place holds nothing, and is not bare.
    pub holds: Option<Place<T>>,
    /// The fields that the target names there (3.7), before any closure. Where the path runs past
    /// what the declared target has, what it names at the last point of the path that it has.
    pub names: FieldSet,
}

impl<T: Types> Held<T> {
    /// The field, or the component of a field, that a *bare* place holds (3.6).
    pub fn bare(&self) -> Option<(usize, &[T::Field])> {
        match &self.holds {
            Some(Place::Field(k, path)) => Some((*k, path)),
            _ => None,
        }
    }
}

impl<T: Types> ConDecl<T> {
    /// The declared target followed down a place's path (3.6, 19.5). At a record's field of
    /// something that is no record value it is the projection.
    pub fn at_place(&self, place: &TargetPlace<T>) -> Held<T> {
        // Back from the place's last step to the nearest one down to which the walk is kept, and forward again from there.
        let (mut ahead, mut back) = (Vec::new(), &place.path.last);
        let mut walked = loop {
            let Some(node) = back else {
                break Walked::Has(self.target[place.index].clone());
            };
            if let Some((con, walked)) = &*node.walked.borrow()
                && *con == self.con
            {
                break walked.clone();
            }
            ahead.push(node);
            back = &node.before;
        };
        for node in ahead.into_iter().rev() {
            walked = match walked {
                Walked::Has(here) => match Self::one_step_down(&here, node.step) {
                    Some(place) => Walked::Has(place),
                    None => Walked::RanOut(here.names()),
                },
                ran_out @ Walked::RanOut(_) => ran_out,
            };
            *node.walked.borrow_mut() = Some((self.con, walked.clone()));
        }
        match walked {
            Walked::Has(here) => Held {
                names: here.names(),
                holds: Some(here),
            },
            Walked::RanOut(names) => Held { holds: None, names },
        }
    }

    fn one_step_down(here: &Place<T>, step: TargetStep<T>) -> Option<Place<T>> {
        match (here, step) {
            (Place::Con(c, args), TargetStep::Con(named, i)) if *c == named => args.get(i).cloned(),
            (Place::Record(fields), TargetStep::Field(f)) => {
                fields.iter().find(|(g, _)| *g == f).map(|(_, p)| p.clone())
            }
            (Place::Field(k, path), TargetStep::Field(f)) => {
                let mut path = path.clone();
                path.push(f);
                Some(Place::Field(*k, path))
            }
            (Place::Other { names }, TargetStep::Field(_)) => Some(Place::Other {
                names: names.clone(),
            }),
            _ => None,
        }
    }
}

// ---------------------------------------------------------------------------------------------
// 3.5, 7.9: what is carried when it is read
// ---------------------------------------------------------------------------------------------

/// The substitutions that the steps of a path have put through its state, in their order (7.9). Each is shared
/// with every state that comes of the one that it was put through.
pub type Trail<T> = Vec<Rc<Rho<T>>>;

/// A value with its type that a state holds to be LOOKED UP, and that no rule reads at every step: a slot's
/// (3.5), and that of a row of a node's record. It is "carried through every later step" (3.5) when it is read:
/// it notes how many of the trail's substitutions it has been put through, and a reader puts the rest
/// through, in their order, by the same [`Sem::under`] that a step would have called. So a reader gets
/// what it would get if every step carried everything, and what nobody reads costs nothing. (Carried at every
/// step, the rows of the records alone cost the cube of a path's length in calls.)
///
/// The fields are private: there is no way to the value but [`Carried::read`] and [`Carried::brought_up`].
pub struct Carried<T: Types> {
    value: T::V,
    ty: Option<T::V>,
    through: u32,
}
copy_type!(Carried);

impl<T: Types> Carried<T> {
    /// `value`, and its type if it has one, as they stand after all of `trail`.
    pub fn new(value: T::V, ty: Option<T::V>, trail: &Trail<T>) -> Carried<T> {
        Carried {
            value,
            ty,
            through: trail.len() as u32,
        }
    }

    /// What is never carried: it is read as it stood.
    pub fn as_it_stood(value: T::V, ty: Option<T::V>) -> Carried<T> {
        Carried {
            value,
            ty,
            through: u32::MAX,
        }
    }

    /// The same, never to be carried from here on. It has just been made, so nothing is owed to it.
    pub fn kept_as_it_stands(self) -> Carried<T> {
        Carried::as_it_stood(self.value, self.ty)
    }

    /// The value and its type as they stand after all of `trail`. Nothing is kept: a caller that holds the state
    /// by a shared reference may stand in a scope that has assumed a face, and what is computed there is not to
    /// outlive that scope.
    pub fn read<S: Sem<T = T>>(
        &self,
        s: &mut S,
        trail: &[Rc<Rho<T>>],
    ) -> Ask<(T::V, Option<T::V>)> {
        // (Under an assumed face a substitution gives the value as that face restricts it. The three places that assume one read
        // nothing that is held so: [`crate::faces`]' check of a face, `lower::pi_over`, and [`State::check`].)
        if !self.is_owed_nothing(trail) {
            s.carries_late();
        }
        let (mut value, mut ty) = (self.value, self.ty);
        for rho in trail.iter().skip(self.through as usize) {
            value = s.under(value, rho)?;
            if let Some(ty) = &mut ty {
                *ty = s.under_type(*ty, rho)?;
            }
        }
        Ok((value, ty))
    }

    /// [`Carried::read`], and the result is kept. For a state that its holder owns: it goes down by value into
    /// whatever scope it is read in, so what is kept in it ends with that scope.
    pub fn brought_up<S: Sem<T = T>>(
        &mut self,
        s: &mut S,
        trail: &Trail<T>,
    ) -> Ask<(T::V, Option<T::V>)> {
        let (value, ty) = self.read(s, trail)?;
        let through = self.through.max(trail.len() as u32);
        *self = Carried { value, ty, through };
        Ok((value, ty))
    }

    /// The value and its type as they are held: for what is owed nothing. That is so of every slot of a label that
    /// [`Label::settled`] has made, and of a column's own slot, which every step brings up to date
    /// ([`State::through`]). In a label that a STOP is told with, something may be owed: after a stop nothing can be
    /// computed, and the words show the slot as it last stood.
    pub fn as_held(&self) -> (T::V, Option<T::V>) {
        (self.value, self.ty)
    }

    /// The value as it is held, with the substitutions that it is still owed, in their order. For a print, which is made when no [`Sem`] is at hand (20.7a).
    pub fn owed<'t>(&self, trail: &'t Trail<T>) -> (T::V, &'t [Rc<Rho<T>>]) {
        let through = (self.through as usize).min(trail.len());
        (self.value, &trail[through..])
    }

    /// How much of the trail had been laid when it was last brought up to date.
    pub fn made_after(&self) -> usize {
        self.through as usize
    }

    /// Whether all of `trail` has been put through it.
    pub fn is_owed_nothing(&self, trail: &[Rc<Rho<T>>]) -> bool {
        self.through as usize >= trail.len()
    }
}

// ---------------------------------------------------------------------------------------------
// 3.5: the label, slots, present values
// ---------------------------------------------------------------------------------------------

/// The label (3.5): the function's left-hand side as it stands, `f p̄`. It is a table of slots; the
/// columns are its roots, and a slot that a split, an opening or 4.7 has taken apart lists its
/// parts. A refusal takes a clone of it (18.2).
pub struct Label<T: Types> {
    /// Which form of text the match is (18.2, `Of.form`).
    pub form: Form,
    /// The argument positions, in order, implicit ones included (11.1: the columns).
    pub columns: Vec<Slot>,
    /// Every slot; a [`Slot`] is a position in this list.
    pub rows: Vec<SlotRow<T>>,
    /// What the steps so far have put through the state: what a slot's value, or a row of a node's record, is owed ([`Carried`]).
    /// It stands here because a label goes wherever those are read: into a refusal, and to a leaf's [`Nodes`].
    pub trail: Trail<T>,
    /// The binders of Δ, and some that have left it, in the order in which the term would bind them if no recursion bound an argument again (3.9, (v)). Empty until the first node.
    pub(crate) plain: Vec<T::Var>,
    /// Whether a recursion has bound an argument again.
    pub(crate) reached: bool,
}
clone_struct!(Label {
    form,
    columns,
    rows,
    trail,
    plain,
    reached
});

/// What a slot holds (3.5).
pub struct SlotRow<T: Types> {
    /// The present value, over Γ , Δ, of what stands there, and its type; a dimension has none.
    pub held: Carried<T>,
    /// The slot's own variable, while it is live: the slot is **direct** (4.2). `None`: the slot is
    /// **indirect**, because its variable has been solved, split or opened, or because 4.7 made
    /// the slot at a value. A variable that is bound again is still itself, under its new binder.
    pub own: Option<T::Var>,
    /// Whether the position is an implicit one.
    pub implicit: bool,
    /// The nested positions that 4.6, 4.7 or 8.1 has made of it.
    pub parts: Parts<T>,
}
clone_struct!(SlotRow {
    held,
    own,
    implicit,
    parts
});

/// The nested positions of a slot (3.5).
pub enum Parts<T: Types> {
    /// None: the slot is whole.
    Whole,
    /// A constructor's fields (4.6; 4.7, row 3), one slot for each declared field, then one for
    /// each dimension.
    Con(T::Con, Vec<Slot>),
    /// A record's components (8.1; 4.7, row 1), in the type's order.
    Tuple(Vec<Slot>, Labels<T>),
}

impl<T: Types> Parts<T> {
    /// Each part, with the step to it.
    pub fn steps(&self) -> impl DoubleEndedIterator<Item = (PatStep<T>, Slot)> + '_ {
        let slots = match self {
            Parts::Whole => &[][..],
            Parts::Con(_, slots) | Parts::Tuple(slots, _) => slots,
        };
        (slots.iter().enumerate()).map(move |(k, slot)| match self {
            Parts::Con(c, _) => (PatStep::Con(*c, k), *slot),
            Parts::Tuple(_, labels) => (labels.step(k), *slot),
            Parts::Whole => unreachable!("it has no part"),
        })
    }

    /// The part to which `step` leads.
    pub fn at(&self, step: PatStep<T>) -> Option<Slot> {
        match (self, step) {
            (Parts::Con(c, slots), PatStep::Con(d, k)) if *c == d => slots.get(k).copied(),
            (Parts::Tuple(slots, labels), _) => labels.part(slots, step).copied(),
            _ => None,
        }
    }
}

impl<T: Types> Clone for Parts<T> {
    fn clone(&self) -> Self {
        match self {
            Parts::Whole => Parts::Whole,
            Parts::Con(c, slots) => Parts::Con(*c, slots.clone()),
            Parts::Tuple(slots, labels) => Parts::Tuple(slots.clone(), labels.clone()),
        }
    }
}

impl<T: Types> Label<T> {
    /// An answer passes; a stop becomes the refusal, told with who asked and about what (19.7). The answer
    /// comes first among the arguments, as in [`settle`], so that `label.asked(s.sort(ty), s, …)`
    /// borrows `s` twice in turn and not at once.
    pub fn asked<S: Sem<T = T>, R>(
        &self,
        answer: Ask<R>,
        s: &mut S,
        by: Asked,
        about: &[Typed<T::V>],
        at: T::At,
    ) -> Result<R, FailedOf<S>> {
        settle(answer, s, || Asking::of(by, about.to_vec()), self, at)
    }

    /// A refusal, made where the premise fails (18.2). It holds the label with every slot's value as it now stands
    /// ([`Label::settled`]): whoever words it reads it when the scopes of the place have ended. A stop that is met on the
    /// way ends the match as a stop at a step would have ended it: it is told, and not the refusal.
    pub fn refused<S: Sem<T = T>>(&self, s: &mut S, why: Why<T>, at: T::At) -> FailedOf<S> {
        match self.settled(s) {
            Ok(label) => Failed::new(why, label, at, s.here()),
            Err(stop) => {
                let asking = Asking::of(Asked::new(Rule::Lowering, Premise::Carrying), Vec::new());
                finish(s, stop, asking, self.clone(), at)
            }
        }
    }

    /// The label with each slot's value and type as they now stand, and nothing owed.
    pub fn settled<S: Sem<T = T>>(&self, s: &mut S) -> Ask<Label<T>> {
        let mut label = self.clone();
        let trail = std::mem::take(&mut label.trail);
        for row in &mut label.rows {
            let (value, ty) = row.held.read(s, &trail)?;
            row.held = Carried::new(value, ty, &label.trail);
        }
        Ok(label)
    }

    /// A slot's value and type as they now stand. Nothing is kept ([`Carried::read`]).
    pub fn read<S: Sem<T = T>>(&self, s: &mut S, slot: Slot) -> Ask<(T::V, Option<T::V>)> {
        self.row(slot).held.read(s, &self.trail)
    }

    /// A slot's value and type as they now stand; they are kept ([`Carried::brought_up`]).
    pub fn brought_up<S: Sem<T = T>>(
        &mut self,
        s: &mut S,
        slot: Slot,
    ) -> Ask<(T::V, Option<T::V>)> {
        self.rows[slot.0 as usize].held.brought_up(s, &self.trail)
    }

    /// `value`, and its type if it has one, which stand as they now are, to be held.
    pub fn held_from_now(&self, value: T::V, ty: Option<T::V>) -> Carried<T> {
        Carried::new(value, ty, &self.trail)
    }

    /// About how many bytes a copy of it holds.
    fn weight(&self) -> usize {
        size_of::<Label<T>>()
            + size_of::<SlotRow<T>>() * self.rows.len()
            + size_of::<Slot>() * self.columns.len()
            + size_of::<Rc<Rho<T>>>() * self.trail.len()
            + size_of::<T::Var>() * self.plain.len()
    }

    /// A copy, counted ([`Sem::holds`]).
    pub fn copied<S: Sem<T = T>>(&self, s: &mut S) -> Label<T> {
        s.holds(self.weight());
        self.clone()
    }

    /// The label with no column.
    pub fn empty(form: Form) -> Label<T> {
        Label {
            form,
            columns: Vec::new(),
            rows: Vec::new(),
            trail: Vec::new(),
            plain: Vec::new(),
            reached: false,
        }
    }

    /// The plain order (3.9, (v)); empty where it is the order in which the term does bind.
    pub fn plain_order(&self) -> &[T::Var] {
        if self.reached { &self.plain } else { &[] }
    }

    /// In [`Label::plain`], `these` come before `x`: those that stood after it, in that order, and then those that are new.
    pub(crate) fn put_before(&mut self, x: T::Var, these: &[T::Var]) {
        let Some(at) = self.plain.iter().position(|y| *y == x) else {
            return;
        };
        let new = Vec::from_iter(these.iter().filter(|y| !self.plain.contains(y)).copied());
        let (ahead, rest): (Vec<_>, Vec<_>) =
            (self.plain.drain(at..)).partition(|y| these.contains(y));
        self.plain.extend([ahead, new, rest].concat());
    }

    /// In [`Label::plain`], `x` has the binder `new`.
    pub(crate) fn is_bound_again(&mut self, x: T::Var, new: T::Var) {
        (self.plain.iter_mut().filter(|y| **y == x)).for_each(|y| *y = new);
    }

    /// A new slot. It is no column and no part until it is listed as one.
    pub fn add(&mut self, row: SlotRow<T>) -> Slot {
        self.rows.push(row);
        Slot((self.rows.len() - 1) as u32)
    }

    /// A new slot that nothing has taken apart, at a value and a type that stand as they now are.
    pub fn add_whole(
        &mut self,
        value: T::V,
        ty: Option<T::V>,
        own: Option<T::Var>,
        implicit: bool,
    ) -> Slot {
        let held = self.held_from_now(value, ty);
        self.add(SlotRow {
            held,
            own,
            implicit,
            parts: Parts::Whole,
        })
    }

    /// What a slot holds.
    pub fn row(&self, slot: Slot) -> &SlotRow<T> {
        &self.rows[slot.0 as usize]
    }

    /// What a slot holds, to change it.
    pub fn row_mut(&mut self, slot: Slot) -> &mut SlotRow<T> {
        &mut self.rows[slot.0 as usize]
    }

    /// The slot whose own variable is `x`.
    pub fn slot_of(&self, x: T::Var) -> Option<Slot> {
        self.rows
            .iter()
            .position(|row| row.own == Some(x))
            .map(|k| Slot(k as u32))
    }

    /// Every slot in the order of columns (4.2): by the argument that it descends from, then depth
    /// first, left to right. A slot comes before its parts.
    pub fn in_order(&self) -> Vec<Slot> {
        let mut order = Vec::with_capacity(self.rows.len());
        let mut todo: Vec<Slot> = self.columns.iter().rev().copied().collect();
        while let Some(slot) = todo.pop() {
            order.push(slot);
            match &self.row(slot).parts {
                Parts::Whole => {}
                Parts::Con(_, parts) | Parts::Tuple(parts, _) => {
                    todo.extend(parts.iter().rev().copied());
                }
            }
        }
        order
    }
}

/// The handle that a leaf gives the elaborator, and the elaborator gives back to
/// [`crate::rec::serve`] (19.8): the nodes above the leaf, from the root down, each with its telescope's
/// present values (3.5), and the label at the leaf, for a call's refusal (18.2). Made by
/// [`State::handle`].
pub struct Nodes<T: Types> {
    /// The records; a [`NodeId`] is a position in this list.
    pub list: Vec<Rc<NodeRecord<T>>>,
    /// The label at the leaf.
    pub label: Label<T>,
}
clone_struct!(Nodes { list, label });

/// What the state records at a split, an opening or a recursion node (3.5): "that node's telescope
/// and the label as it then stood", with each entry's present value, "carried through every later
/// step as a slot's is".
pub struct NodeRecord<T: Types> {
    /// What the node is.
    pub kind: NodeKind<T>,
    /// The text on whose account it stands: the first pattern, or the first call, that asked for it.
    pub at: T::At,
    /// The node's telescope, in Δ's order at the node; then, in a case, what the case has bound.
    pub telescope: Vec<Present<T>>,
    /// The columns' values **as the label then stood**, over the node's telescope as it then was:
    /// 11.8's p̄. These are not carried: 11.8, 3 puts θ through them, which replaces every variable
    /// of that telescope. So they are among the few things in a state that may name what has left Δ.
    pub columns: Vec<ColumnThen<T>>,
}
clone_struct!(NodeRecord {
    kind,
    at,
    telescope,
    columns
});

/// A column's value as the label stood at a node.
pub struct ColumnThen<T: Types> {
    /// The value.
    pub value: T::V,
    /// Its type; a dimension has none, and is compared by [`Sem::dims_equal`].
    pub ty: Option<T::V>,
}
copy_type!(ColumnThen);

/// What a node is (4.3).
pub enum NodeKind<T: Types> {
    /// A split (5.1), an absurd one among them (4.8).
    Split,
    /// An opening (8.1); with its fields, if a record's pattern has asked for it at a declared record (5.4).
    Opening(Option<Rc<Fields<T>>>),
    /// `ind y` (11.6): it is a split too.
    Ind(Recursion<T>),
    /// `rec y` (11.7).
    Rec(Recursion<T>),
}

impl<T: Types> Clone for NodeKind<T> {
    fn clone(&self) -> Self {
        match self {
            NodeKind::Split => NodeKind::Split,
            NodeKind::Opening(fields) => NodeKind::Opening(fields.clone()),
            NodeKind::Ind(r) => NodeKind::Ind(r.clone()),
            NodeKind::Rec(r) => NodeKind::Rec(r.clone()),
        }
    }
}

/// The fields of a declared record that a record's pattern has opened (5.4).
pub struct Fields<T: Types> {
    /// The record's place.
    pub place: PatPlace<T>,
    /// Its slot, whose parts are the fields'.
    pub slot: Slot,
    /// By field.
    pub rest_on: Vec<FieldRests>,
}

/// What a recursion node keeps for its calls (11.3, 11.8).
pub struct Recursion<T: Types> {
    /// X.
    pub sort: T::Sort,
    /// y's place: where the calls that it serves descend.
    pub place: PatPlace<T>,
    /// The calls that 11.3 gave it, each with what only the search knew of it.
    pub serves: Vec<Served<T>>,
    /// ē **as it stood at the node**, over the node's telescope as it then was. Like
    /// [`NodeRecord::columns`] it is not carried: 11.8, 5's `ē[ρ ≔ s̄]` is `ē[θ]`, by [`Present::was`].
    pub indices: Vec<Typed<T::V>>,
    /// G **as it stood at the node**; never carried: 11.8, 4 puts θ through it. The served term is stated
    /// at `Π Δᵍ. G[θ]`, where the motive binds Δᵍ's dimensions as lines (15.4).
    pub goal: T::V,
    /// At a node of a block of functions (11.9): the block's members. Nothing at a lone function's
    /// node. It is never carried: [`State::through`] leaves it alone.
    pub block: Option<Rc<Vec<Member<T>>>>,
    /// The entries of the reach that ē names (11.5, "By the indices", steps 2 to 4), by the binders that they had at the
    /// node. 11.8, 5's `refl`s hold what a call has at such an entry to the part's own index: the call has no choice there.
    /// A datum of the derivation, read by [`crate::rec::takes_by_the_calls_choice`] alone. (At a node of a block these are binders of the function
    /// in whose tree the node stands. A call of another member goes by that member's own telescope, of whose indices nothing
    /// is kept: there nothing is exempt.)
    pub pinned: Vec<T::Var>,
    /// [`State::solved_places`], at the node.
    pub solved: Vec<PatPlace<T>>,
}
clone_struct!(Recursion {
    sort,
    place,
    serves,
    indices,
    goal,
    block,
    pinned,
    solved
});

/// A member of a block of functions, as a node of the block keeps it for its calls (11.9, 11.8).
pub struct Member<T: Types> {
    /// The data type of its recursion variable.
    pub sort: T::Sort,
    /// The place of its recursion variable.
    pub place: PatPlace<T>,
    /// The member's root telescope as it stood; never carried.
    pub telescope: Vec<Present<T>>,
    /// Its columns' values as its label stood at the root.
    pub columns: Vec<ColumnThen<T>>,
    /// ē of its recursion variable's type, as it stood.
    pub indices: Vec<Typed<T::V>>,
    /// Its goal, as it stood at the root ([`Recursion::goal`]).
    pub goal: T::V,
    /// j: which component of its sort's motive it is; nothing where its sort has one member.
    pub component: Option<usize>,
}
clone_struct!(Member {
    sort,
    place,
    telescope,
    columns,
    indices,
    goal,
    component
});

/// A call that a node serves (11.3, 4), with what 11.8 needs and only the search, which compared the
/// call's text with its clause's patterns, could tell.
pub struct Served<T: Types> {
    /// The call.
    pub call: CallId,
    /// Which member of the block is called (11.9); 0 at a lone function.
    pub of: usize,
    /// The steps from y's place down to the part at which the call descends (11.8, 1).
    pub steps: Vec<Down<T>>,
    /// How many arguments t̄ the part `z t̄` of an infinitary field is applied to; else none.
    pub applied: usize,
    /// The columns of Σ at which the call repeats: `CallsEquationFails`'s `to_write_out`.
    pub repeats: Vec<u32>,
}
clone_struct!(Served {
    call,
    of,
    steps,
    applied,
    repeats
});

/// `call`'s entry among the calls that a node serves, which stand in the order of their numbers: whoever makes such a list
/// sorts it ([`crate::rec`]). By bisection: every call of a body asks, at the leaf and when it is served, and a search from
/// the front for each costs the square of their number, which no step counts.
pub fn served_among<T: Types>(serves: &[Served<T>], call: CallId) -> Option<&Served<T>> {
    let k = serves.binary_search_by_key(&call, |served| served.call);
    k.ok().map(|k| &serves[k])
}

/// A step `c.k` down to a part (11.8, 1).
pub struct Down<T: Types> {
    /// c.
    pub con: T::Con,
    /// k: the field's declared position.
    pub field: usize,
    /// i: it is c's i-th recursive field, from 0.
    pub nth: usize,
}
copy_type!(Down);

impl<T: Types> NodeRecord<T> {
    /// About how many bytes it holds ([`Sem::holds`]).
    pub fn weight(&self) -> usize {
        size_of::<NodeRecord<T>>()
            + size_of::<Present<T>>() * self.telescope.len()
            + size_of::<ColumnThen<T>>() * self.columns.len()
    }
}

/// An entry of a node's telescope with its present value (3.5, 11.8).
pub struct Present<T: Types> {
    /// The binder that the entry had at the node: what θ replaces (11.8, 3).
    pub was: T::Var,
    /// For a dimension, the key of its cube as it stood at the node (the cube's first dimension): P
    /// binds each cube by one `ext`, so a served call applies the hypothesis to all the dimensions of
    /// one cube at once, by one `ext_app` (11.8). Nothing for a variable.
    pub cube: Option<T::Var>,
    /// Its type as it stood at the node, NOT carried: 11.8, 5 asks an argument with no place to have
    /// "the type that P gives it there", which is this under θ. A dimension has none.
    pub was_ty: Option<T::V>,
    /// Which part of the node's telescope it is.
    pub part: Part,
    /// The pattern place at which it stood, if at one.
    pub place: Option<PatPlace<T>>,
    /// What the steps since have made of it: "a split puts `c Δc` for it, a solution its solution,
    /// a binding again the new variable" (11.8); and the present type, of which a dimension has none.
    pub held: Carried<T>,
}
clone_struct!(Present {
    was,
    cube,
    was_ty,
    part,
    place,
    held
});

/// Which part of a node's telescope an entry is (5.1, 11.5 to 11.7).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Part {
    /// Before the variable in hand and before the reach: left in place.
    Before,
    /// Of the reach Σ: bound again, as a copy.
    Reach,
    /// The variable in hand: x, or y.
    InHand,
    /// After the variable in hand, and movable: bound again.
    After,
    /// After the variable in hand, and it stays.
    Stays,
    /// Of Δᵍ (15.4): after the variable in hand and bound again like the rest, but a call's d̄ stops
    /// before it (11.8, 4).
    BroughtIn,
    /// An index variable ȳₖ of a `rec` node.
    Index(usize),
    /// An equation that the node put, by its index position.
    Equation(usize),
    /// A field of the case, by its declared position.
    Field(usize),
    /// The hypothesis of that field.
    Hypothesis(usize),
    /// H.
    Below,
    /// A component, by its position among the record's fields.
    Component(usize),
}

// ---------------------------------------------------------------------------------------------
// 3.7: fields and the block
// ---------------------------------------------------------------------------------------------

/// The case whose equations are being taken (5.2, 3.7). It stands in the state from the case's
/// start until no equation of it is left; beneath, its fields "are variables like any other".
pub struct CaseInHand<T: Types> {
    /// The split.
    pub node: NodeId,
    /// X's declaration.
    pub declared: Rc<Declared<T>>,
    /// c's position in it.
    pub con: usize,
    /// What has become of each declared field.
    pub fields: Vec<FieldNow<T>>,
    /// The cubes that stood before the place where x stood, each by its key: under this case's
    /// equations they stay (3.4, 3).
    pub cubes_before: Vec<T::Var>,
    /// The split's span.
    pub at: T::At,
}
clone_struct!(CaseInHand {
    node,
    declared,
    con,
    fields,
    cubes_before,
    at
});

/// What has become of a field of the case in hand (3.7).
pub enum FieldNow<T: Types> {
    /// Unsolved: a live variable.
    Unsolved(T::Var),
    /// Opened (8.2): it counts as its components.
    Opened(Kids<(T::Field, FieldNow<T>)>),
    /// Solved by 7.5 or 7.6: it has left Δ.
    Solved,
    /// Unsolved, and held by a bare place whose equation One element discharged (7.1): it is a live
    /// variable, and is out of later blocks.
    Spared(T::Var),
}

impl<T: Types> Clone for FieldNow<T> {
    fn clone(&self) -> Self {
        match self {
            FieldNow::Unsolved(x) => FieldNow::Unsolved(*x),
            FieldNow::Opened(parts) => FieldNow::Opened(parts.clone()),
            FieldNow::Solved => FieldNow::Solved,
            FieldNow::Spared(x) => FieldNow::Spared(*x),
        }
    }
}

/// Each goes down by a loop: record types nest in a field's type as deep as the declarations make them
/// ([`Kids`]).
impl<T: Types> FieldNow<T> {
    /// Whether `x` is this field, or one of its components.
    pub fn holds(&self, x: T::Var) -> bool {
        let mut todo = vec![self];
        while let Some(field) = todo.pop() {
            match field {
                FieldNow::Unsolved(y) | FieldNow::Spared(y) if *y == x => return true,
                FieldNow::Opened(parts) => todo.extend(parts.iter().map(|(_, part)| part)),
                FieldNow::Unsolved(_) | FieldNow::Spared(_) | FieldNow::Solved => {}
            }
        }
        false
    }

    /// How far a path of components leads into the field: the last point reached, and the path that
    /// remains. `(Unsolved(x), rest)` with a path left is an unsolved component of x that nobody has
    /// opened yet, which is the normal case at Field's guard (7.5: "nothing is opened before the two
    /// cases have said who is solved"); `(Solved, _)` is solved.
    pub fn reach<'a, 'p>(&'a self, path: &'p [T::Field]) -> (&'a FieldNow<T>, &'p [T::Field]) {
        let (mut here, mut path) = (self, path);
        while let (FieldNow::Opened(parts), Some((first, rest))) = (here, path.split_first())
            && let Some((_, part)) = parts.iter().find(|(f, _)| f == first)
        {
            (here, path) = (part, rest);
        }
        (here, path)
    }

    /// [`FieldNow::reach`], to change what is reached: 8.2 sets [`FieldNow::Opened`] there.
    pub fn reach_mut<'a, 'p>(
        &'a mut self,
        path: &'p [T::Field],
    ) -> (&'a mut FieldNow<T>, &'p [T::Field]) {
        let (mut here, mut path) = (self, path);
        loop {
            let next = match (&*here, path.split_first()) {
                (FieldNow::Opened(parts), Some((first, _))) => {
                    parts.iter().position(|(f, _)| f == first)
                }
                _ => None,
            };
            match (here, next) {
                (FieldNow::Opened(parts), Some(k)) => {
                    here = &mut parts.make_mut()[k].1;
                    path = &path[1..];
                }
                (here, _) => return (here, path),
            }
        }
    }

    /// Pushes the variable of each unsolved component onto `out`, in the components' order.
    fn unsolved_into(&self, out: &mut Vec<T::Var>) {
        let mut todo = vec![self];
        while let Some(field) = todo.pop() {
            match field {
                FieldNow::Unsolved(x) => out.push(*x),
