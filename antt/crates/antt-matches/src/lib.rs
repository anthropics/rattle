






                $name { $($field: self.$field.clone()),* }
                *self
            fn clone(&self) -> Self {
            fn clone(&self) -> Self {
            }
            }
        impl<T: $crate::sem::Types> Clone for $name<T> {
        impl<T: $crate::sem::Types> Clone for $name<T> {
        impl<T: $crate::sem::Types> Copy for $name<T> {}
        }
        }
    ($name:ident { $($field:ident),* $(,)? }) => {
    ($name:ident) => {
    };
    };
#![allow(clippy::type_complexity)]
#![forbid(unsafe_code)]
#![warn(missing_docs)]
#[cfg(antt_second_reading)]
#[cfg(test)]
// Copyright 2026 Anthropic PBC
// Every signature here names its types through `S::T`: that is the seal's "generic noise" (19.1, "What
// function gives back, which a reader of an interface wants to see.
// it costs"), and clippy counts it as complexity. An alias for each answer would hide what a
// SPDX-License-Identifier: Apache-2.0
//!
//!
//!
//!
//!
//!
//!
//!
//!
//!         Err(more) => matches!(judge::value_head(s, value, &more)?, Head::Variable(_)),
//!         Ok(_one_element) => false,
//!     !s.surely_free_of(v, seg, Key(()))
//!     Ok(judge::converts(s, a, b, ty)?.is_ok())
//!     Ok(match judge::elements(s, ty)? {
//!     })
//!    alone: it can be copied, stored and handed back, and nothing else;
//!    family of types, [`sem::Types`], in which a value is an associated type bound by `Copy`
//! # The modules
//! # What rustc refuses
//! 1. its `Cargo.toml` names no other crate, so no path to a term's type resolves here;
//! 2. all its code is generic over one trait, [`sem::Sem`], and all its data over that trait's
//! 3. `#![forbid(unsafe_code)]`.
//! 6.4's fast yes, whose `false` hangs on a spelling, cannot be asked: its key cannot be made.
//! [`judge::type_head_or_none`], whose name says what it is.
//! [`judge`] (a yes is a value, 19.3; "lives before", section 6), [`text`] (the text as a type),
//! [`lower`], [`rec`], [`elim`], [`faces`], [`statement`], [`wait`]. Each of those files begins with the
//! [`sem`] (the trait, and the plain data that crosses it), [`stop`] (stops are sticky, 19.7),
//! [`state`] (section 3), [`why`] (refusals as data, section 18) and [`deriv`] (the derivation as
//! ```
//! ```
//! ```
//! ```
//! ```
//! ```
//! ```
//! ```
//! ```
//! ```
//! ```
//! ```
//! ```
//! ```
//! ```
//! ```
//! ```
//! ```
//! ```
//! ```
//! ```
//! ```compile_fail,E0277
//! ```compile_fail,E0310
//! ```compile_fail,E0369
//! ```compile_fail,E0423
//! ```compile_fail,E0423
//! ```compile_fail,E0423
//! ```compile_fail,E0423
//! ```compile_fail,E0423
//! ```compile_fail,E0451
//! ```compile_fail,E0451
//! ```compile_fail,E0451
//! ```compile_fail,E0451
//! ```compile_fail,E0451
//! ```compile_fail,E0451
//! ```compile_fail,E0451
//! ```compile_fail,E0451
//! ```compile_fail,E0616
//! `bad4_*.rs` (19.1, "Tried").
//! A neutral's parts (2.3b) are seen by 2.3c's reading alone, at a type that is KNOWN to be firm (2.3a): neither that token nor
//! A step of a derivation cannot be made from its parts alone ([`deriv`]):
//! A value cannot be compared:
//! A value's head form is asked at a type that is KNOWN to have more than one element (2.3's last line): the
//! A yes cannot be made by hand, nor a no (19.3):
//! An equation at a record type is taken apart by its sides, or after a solution has passed on, only on the yeses of 2.3e's
//! and 7.6's judgments ([`deriv::Apart`]): neither "shut" nor "hangs past w" can be made by hand.
//! and the plain operation wants the key:
//! antt-matches: pattern matches compiled to eliminators, by code that cannot read a core term.
//! ask the form too, above one element; they see whether it is one, and its head, and no part of its spine.)
//! core term only through a handful of judgments. This crate makes rustc hold that (19.1):
//! data: the seam between the code that decides and the code that emits).
//! Each of these texts tries what the design forbids, from outside the crate, and `cargo test` holds
//! fn any<S: Sem>(a: &V<S>) -> &dyn std::any::Any { a }
//! fn asked<S: Sem>(s: &mut S, a: V<S>, b: V<S>, ty: V<S>) -> Ask<bool> {
//! fn asked<S: Sem>(s: &mut S, ty: V<S>) { let _ = judge::one_element(s, NotAsked { ty }); }
//! fn asked<S: Sem>(s: &mut S, ty: V<S>) { let _ = s.type_head_plainly(ty, Key(())); }
//! fn asked<S: Sem>(s: &mut S, v: Typed<V<S>>) { let _ = s.neutral_plainly(v, Key(())); }
//! fn asked<S: Sem>(s: &mut S, v: Typed<V<S>>) { let _ = s.value_head_plainly(v, Key(())); }
//! fn forged<S: Sem>(a: V<S>) -> Converts<S::T> { Converts { a, b: a, at: None } }
//! fn forged<S: Sem>(a: V<S>) -> Differs<S::T> { Differs { a, b: a, at: None } }
//! fn forged<S: Sem>(t: Typed<V<S>>) -> Shut<S::T> { Shut { t } }
//! fn forged<S: Sem>(ty: V<S>) -> Firm<S::T> { Firm { ty } }
//! fn forged<S: Sem>(ty: V<S>) -> MoreThanOne<S::T> { MoreThanOne { ty } }
//! fn forged<S: Sem>(ty: V<S>) -> NoEta<S::T> { NoEta { ty, universe: false } }
//! fn forged<S: Sem>(x: Subject<V<S>>, w: Var<S>) -> HangsPast<S::T> { HangsPast { x, w } }
//! fn forged<T: Types>(parts: SolutionParts<T>) -> Solution<T> { Solution(parts) }
//! fn is_a_variable<S: Sem>(s: &mut S, value: V<S>, ty: V<S>) -> Ask<bool> {
//! fn names<S: Sem>(s: &mut S, v: V<S>, seg: &Segment<S::T>) -> bool {
//! fn peek<S: Sem>(s: &mut S) { let _ = s.first_stop().0; }
//! fn print<S: Sem>(a: V<S>) -> String { format!("{:?}", a) }
//! fn same<S: Sem>(a: V<S>, b: V<S>) -> bool { a == b }
//! has texts that try what the design forbids; rustc refuses each.
//! nor cast down:
//! nor printed:
//! One element cannot be asked of a type whose head form nobody has asked, nor at a data type or a universe (7.1):
//! only be made inside the crate or by an implementation, are the specification's eleven texts
//! premise 4"). The design's first principle (1.2, P1) is that the code that decides learns of a
//! signatures by which the others call it.
//! So "the deciding code cannot see a term" is: this crate compiles. The last section of this page
//! So does a type's head form (2.2): it is had by [`judge::formed`], which refuses at *none* by itself, or by
//! stands beside a text of the same shape that does compile.) The same attempts, and those that can
//! that it does not compile. (The error's number is checked on a nightly toolchain alone; so each
//! The interface, on which every other module is built:
//! the one that says "no η at any instance" (2.3d) can be made by hand, and the plain operation wants the key. (2.3e's parts
//! The rules are those of the matches specification; a comment cites one by its number ("7.6,
//! The rules themselves: [`depend`], [`unify`], [`tree`], [`split`],
//! The token cannot be made by hand:
//! type comes out of the token, which comes of the question about that type.
//! use antt_matches::sem::Sem;
//! use antt_matches::sem::{Sem, V};
//! use antt_matches::sem::{Sem, V};
//! use antt_matches::sem::{Sem, V};
//! use antt_matches::{deriv::{Solution, SolutionParts}, sem::Types};
//! use antt_matches::{judge, sem::{Ask, Sem, V}};
//! use antt_matches::{judge::Converts, sem::{Sem, V}};
//! use antt_matches::{judge::Differs, sem::{Sem, V}};
//! use antt_matches::{judge::Firm, sem::{Sem, V}};
//! use antt_matches::{judge::HangsPast, sem::{Sem, Subject, V, Var}};
//! use antt_matches::{judge::Key, sem::{Segment, Sem, V}};
//! use antt_matches::{judge::Key, sem::{Sem, Typed, V}};
//! use antt_matches::{judge::Key, sem::{Sem, Typed, V}};
//! use antt_matches::{judge::Key, sem::{Sem, V}};
//! use antt_matches::{judge::MoreThanOne, sem::{Sem, V}};
//! use antt_matches::{judge::NoEta, sem::{Sem, V}};
//! use antt_matches::{judge::Shut, sem::{Sem, Typed, V}};
//! use antt_matches::{judge::{self, Head}, sem::{Ask, Sem, V}};
//! use antt_matches::{judge::{self, NotAsked}, sem::{Sem, V}};
//! What is allowed: to hand a value back to a judgment, and to read the answer.
//! What stopped a match cannot be looked into (19.7):
//! }
//! }
//! }
///
/// `#[derive(Clone)]` would ask `T: Clone` of the family itself, which is a marker and owes nothing.
/// `Clone` and `Copy` for a type that is generic in `T: Types` and all of whose parts are `Copy`.
/// `Clone` for a struct that is generic in `T: Types`, field by field.
/// The reason is [`clone_struct`]'s.
/// What must be cloned is `T`'s associated types, which the trait bounds.
macro_rules! clone_struct {
macro_rules! copy_type {
pub mod deriv;
pub mod elim;
pub mod faces;
pub mod flip;
pub mod judge;
pub mod lower;
pub mod model;
pub mod rec;
pub mod sem;
pub mod split;
pub mod state;
pub mod statement;
pub mod stop;
pub mod text;
pub mod tree;
pub mod unify;
pub mod wait;
pub mod why;
pub use judge::depend;
}
}
