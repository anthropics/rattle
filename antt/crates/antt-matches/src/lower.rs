














                                None
                                Some(s.quote(value)?)
                            .fold(value, |value, later| later.lam(s, value));
                            .iter()
                            .rev()
                            continue;
                            Ok(if s.assume(face)? {
                            } else {
                            })
                        // If the context says that it cannot, the face is left out and nothing is demanded there.
                        // The face stands over the cube's own new dimensions, so in general it can hold.
                        // The value at φₖ stands under φₖ alone (14.1), so it is read back there.
                        at_faces.push((face, value));
                        dims: dims.iter().map(|d| d.0).collect(),
                        faces: c.faces.clone(),
                        let Face { face, value, .. } = moved;
                        let Some(value) = value else {
                        let value = made[i + 1..]
                        let value = s.scope(|s| {
                        moved.through(s, &rho)?;
                        rho = rho.and(was.0, new.1);
                        })?;
                        };
                    for &(mut moved) in faces {
                    for (was, new) in c.dims.iter().zip(&dims) {
                    let dims = s.fresh_dims(&hints);
                    let dom = s.quote_type(ty)?;
                    let hints: Vec<Hint<S::T>> = c.dims.iter().map(|d| Hint::Like(d.0)).collect();
                    let mut at_faces = Vec::with_capacity(faces.len());
                    let new = Bound::fresh(s, ty, Hint::Like(v.bound.var));
                    let ty = s.under_type(v.bound.ty, &rho)?;
                    made.push(Rebound::Cube {
                    made.push(Rebound::Variable { var: new.var, dom });
                    rho = rho.and(v.bound.var, new.value);
                    s.ext(dims, ty, at_faces)
                    }
                    }
                    });
                Entry::Cube(c) => {
                Entry::Variable(v) => {
                let dims = c.dims.iter().map(|i| s.var(i.0)).collect();
                Rebound::Cube { dims, faces } => {
                Rebound::Variable { var, dom } => s.pi(*var, dom.clone(), ty),
                term = apply(s, term, std::mem::take(&mut plain));
                term = s.ext_app(term, dims);
                }
                }
                }
            // An entry at a pretype stays (3.4), so it is in no Ξ.
            Entry::Cube(c) => args.extend(c.dims.iter().map(|i| s.var(i.0))),
            Entry::Cube(c) => {
            Entry::Variable(v) => args.push(s.var(v.bound.var)),
            Entry::Variable(v) => plain.push(s.var(v.bound.var)),
            let dims: Vec<Var<S>> = c.dims.iter().map(|i| i.0).collect();
            match entry {
            Rebound::Cube { dims, .. } => s.ext_lam(dims, body),
            Rebound::Variable { var, .. } => s.lam(*var, body),
            s.ext_lam(&dims, body)
            SortOf::Kan(l) => s.lv_join(level, l),
            SortOf::Pretype => level,
            ty = match &made[i] {
            }
            }
            };
        .filter_map(Entry::as_variable)
        .fold(base, |level, v| match v.sort {
        // (one substitution, which grows: [`crate::sem::Rho::and`])
        dims: Vec<T::Var>,
        Entry::Cube(c) => {
        Entry::Variable(v) => s.lam(v.bound.var, body),
        faces: Vec<Face<T>>,
        for entry in xi {
        for i in (0..made.len()).rev() {
        let dom = s.quote_type(b.ty)?;
        let goal = s.under_type(goal, &rho)?;
        let mut made: Vec<Rebound<S::T>> = Vec::with_capacity(xi.len());
        let mut rho = s.bind(&puts);
        let mut ty = s.quote_type(goal)?;
        match entry {
        match entry {
        match self {
        Ok(ty)
        ty = s.pi(b.var, dom, ty);
        }
        }
        }
        }
        }
        }
        })
    /// `(z : dom) →`.
    /// `(ī : 𝕀) → … [ φₖ ↦ … ]`: the new dimensions, and the old cube's faces with their values.
    /// `λ` over this binder.
    apply(s, term, plain)
    args
    args: Vec<Tm<S>>,
    binders.rev().fold(body, |body, x| s.lam(x, body))
    binders: impl DoubleEndedIterator<Item = Var<S>>,
    body: Tm<S>,
    Cube {
    f: Tm<S>,
    fn lam<S: Sem<T = T>>(&self, s: &mut S, body: T::Tm) -> T::Tm {
    for b in binders.iter().rev() {
    for entry in entries {
    for entry in xi {
    goal: V<S>,
    if args.is_empty() { f } else { s.app(f, args) }
    indices_and_scrutinee, leaf, left_type, member, method, motive, named_above, named_at_the_root,
    let (mut term, mut plain) = (f, args);
    let mut args = Vec::with_capacity(entries.len());
    let mut ty = cod;
    Ok(ty)
    opening, over_the_fields, rec, rec_below, split, split_at_the_root, split_in_a_step, step_of,
    OwnArguments, below_type, beneath_the_front, bound_beneath_the_eliminator,
    puts: Vec<(Var<S>, V<S>)>,
    s.scope(|s| {
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    values.into_iter().map(|v| s.quote(v)).collect()
    values: impl IntoIterator<Item = V<S>>,
    Variable { var: T::Var, dom: T::Tm },
    xi.iter()
    xi.iter().rev().fold(body, |body, entry| match entry {
    xi: &[Entry<S::T>],
    xi: &[Entry<S::T>],
    }
    }
    }
    }
    })
    })
    },
#[cfg(test)]
) -> Ask<Tm<S>> {
) -> Ask<Vec<Tm<S>>> {
) -> Tm<S> {
) -> Tm<S> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//!
//!
//!
//! (14.1), and it leaves out of the extension type a face that cannot hold.
//! ([`crate::stop::settle`]), with [`crate::sem::Rule::Lowering`] for the rule.
//! **How a term is built.** A record holds values. What a motive binds for itself (w' and q' of 7.9, α
//! **Levels:** it reads them off types and joins them, and compares none. A level can still be open here, or be
//! 11.7, 11.9.6 and 15.4.
//! [`carry`] has 9.2; `steps` the terms of sections 7 and 8.2; `nodes` those of 5.1, 8.1, 9.7, 11.6,
//! [`Sem::fresh`], in a [`Sem::scope`] that ends with the motive. The values are put through the
//! `pi_over` also asks [`Sem::assume`], at each face of a cube: it reads the face's value back under the face
//! apart: it is evaluated somewhere else and read back there.
//! deciding code (19.6). A function here that can stop (a read-back, an evaluation, a
//! derived definition) answers through [`Ask`], and it refuses nothing. Whoever calls it settles the stop
//! instantiated later, so none picks a term's form: `no_confusion`'s padding goes by the declaration (9.5).
//! of 7.2 and 7.7, the ȳ and x' of 5.1, the new binders of a `Π Ξ`) is made here by
//! substitution that sends the old binders to those, read back, and bound. So a type is never taken
//! The emitting code takes the records of [`crate::deriv`] and picks nothing. It is sealed like the
//! The files: this one has 9.3 (`Π Ξ`, `λ Ξ`, the application to Ξ) and 9.5's join of levels;
//! The lowering: conventions, binders, levels, and every emitted form (section 9).
///
/// 9.5: the level of `Π Ξ. G`, where `G : Type base`: `base` joined with the level of each type that is
/// 9.7's `e Δᵍ`: `Π Δᵍ. G` is the pretype goal itself (15.4), no extension type.
/// `[x̂/x]`). Each entry gets a new binder, and later types are stated over the new binders.
/// `f args Ξ`, `f args` of type `Π Ξ. G` (9.3): a variable for a variable, ī for a cube. The kernel has two
/// `f args`; f itself at no argument.
/// `λ Ξ. body` (9.3): a variable by its binder, a cube by `λ ī`, which is the abstraction of its extension
/// `λ` over plain binders, in order.
/// `Π Ξ[puts]. G[puts]` (9.3; section 14's `B(Ξ ; G)`). `xi` is Ξ as it stood, in the state's order, with
/// `Π` over plain binders, in order, each at the read-back of its type.
/// A binder that a `Π Ξ` has made for itself.
/// A cube gives the extension type over its dimensions of all that follows it; its values at faces,
/// a cube's dimensions go at once, by the application of that type, between the plain arguments.
/// applications at a dimension, and the term says which: `Π Ξ` binds a cube by its extension type, so all of
/// bound. A cube binds dimensions, which have no level.
/// nothing in it that stays; `puts` is what the caller's own binders stand for (`[w'/w , q'/q]`,
/// The entries as PLAIN arguments, a dimension too: what a function from 𝕀, a pretype, is applied to. So is
/// The read-back of each value.
/// This one builds a term; `apply_over` in `crate::faces` is the same rule on values.
/// type. `xi` carries the very binders that `body` names.
/// which the state holds applied (3.3), are abstracted over what follows the cube, as the goal is.
enum Rebound<T: Types> {
impl<T: Types> Rebound<T> {
mod family;
mod nodes;
mod steps;
mod tests;
pub mod carry;
pub use family::{ap_at_the_forced, the_free_fields};
pub use nodes::{
pub use steps::{RecordShape, record_ap, record_rest_type, step, steps};
pub(crate) fn apply<S: Sem>(s: &mut S, f: Tm<S>, args: Vec<Tm<S>>) -> Tm<S> {
pub(crate) fn apply_over<S: Sem>(
pub(crate) fn args_of<S: Sem>(s: &mut S, entries: &[Entry<S::T>]) -> Vec<Tm<S>> {
pub(crate) fn lam_all<S: Sem>(
pub(crate) fn lam_over<S: Sem>(s: &mut S, xi: &[Entry<S::T>], body: Tm<S>) -> Tm<S> {
pub(crate) fn level_over<S: Sem>(s: &mut S, xi: &[Entry<S::T>], base: Lv<S>) -> Lv<S> {
pub(crate) fn pi_all<S: Sem>(s: &mut S, binders: &[Bound<S::T>], cod: Tm<S>) -> Ask<Tm<S>> {
pub(crate) fn pi_over<S: Sem>(
pub(crate) fn quote_all<S: Sem>(
use crate::sem::{Ask, Bound, Hint, Lv, Sem, SortOf, Tm, Types, V, Var};
use crate::state::{Entry, Face};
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
};
