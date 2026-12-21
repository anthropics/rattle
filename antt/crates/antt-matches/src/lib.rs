// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! antt-matches: pattern matches compiled to eliminators, by code that cannot read a core term.
//!
//! The rules are those of the matches specification; a comment cites one by its number ("7.6,
//! premise 4"). The design's first principle (1.2, P1) is that the code that decides learns of a
//! core term only through a handful of judgments. This crate makes rustc hold that (19.1):
//!
//! 1. its `Cargo.toml` names no other crate, so no path to a term's type resolves here;
//! 2. all its code is generic over one trait, [`sem::Sem`], and all its data over that trait's
//!    family of types, [`sem::Types`], in which a value is an associated type bound by `Copy`
//!    alone: it can be copied, stored and handed back, and nothing else;
//! 3. `#![forbid(unsafe_code)]`.
//!
//! So "the deciding code cannot see a term" is: this crate compiles. The last section of this page
//! has texts that try what the design forbids; rustc refuses each.
//!
//! # The modules
//!
//! The interface, on which every other module is built:
//! [`sem`] (the trait, and the plain data that crosses it), [`stop`] (stops are sticky, 19.7),
//! [`judge`] (a yes is a value, 19.3; "lives before", section 6), [`text`] (the text as a type),
//! [`state`] (section 3), [`why`] (refusals as data, section 18) and [`deriv`] (the derivation as
//! data: the seam between the code that decides and the code that emits).
//!
//! The rules themselves: [`depend`], [`unify`], [`tree`], [`split`],
//! [`lower`], [`rec`], [`elim`], [`faces`], [`statement`], [`wait`]. Each of those files begins with the
//! signatures by which the others call it.
//!
//! # What rustc refuses
//!
//! Each of these texts tries what the design forbids, from outside the crate, and `cargo test` holds
//! that it does not compile. (The error's number is checked on a nightly toolchain alone; so each
//! stands beside a text of the same shape that does compile.) The same attempts, and those that can
//! only be made inside the crate or by an implementation, are the specification's eleven texts
//! `bad4_*.rs` (19.1, "Tried").
//!
//! What is allowed: to hand a value back to a judgment, and to read the answer.
//! ```
//! use antt_matches::{judge, sem::{Ask, Sem, V}};
//! fn asked<S: Sem>(s: &mut S, a: V<S>, b: V<S>, ty: V<S>) -> Ask<bool> {
//!     Ok(judge::converts(s, a, b, ty)?.is_ok())
//! }
//! ```
//! A value cannot be compared:
//! ```compile_fail,E0369
//! use antt_matches::sem::{Sem, V};
//! fn same<S: Sem>(a: V<S>, b: V<S>) -> bool { a == b }
//! ```
//! nor printed:
//! ```compile_fail,E0277
//! use antt_matches::sem::{Sem, V};
//! fn print<S: Sem>(a: V<S>) -> String { format!("{:?}", a) }
//! ```
//! nor cast down:
//! ```compile_fail,E0310
//! use antt_matches::sem::{Sem, V};
//! fn any<S: Sem>(a: &V<S>) -> &dyn std::any::Any { a }
//! ```
//! A yes cannot be made by hand, nor a no (19.3):
//! ```compile_fail,E0451
//! use antt_matches::{judge::Converts, sem::{Sem, V}};
//! fn forged<S: Sem>(a: V<S>) -> Converts<S::T> { Converts { a, b: a, at: None } }
//! ```
//! ```compile_fail,E0451
//! use antt_matches::{judge::Differs, sem::{Sem, V}};
//! fn forged<S: Sem>(a: V<S>) -> Differs<S::T> { Differs { a, b: a, at: None } }
//! ```
//! A step of a derivation cannot be made from its parts alone ([`deriv`]):
//! ```compile_fail,E0423
//! use antt_matches::{deriv::{Solution, SolutionParts}, sem::Types};
//! fn forged<T: Types>(parts: SolutionParts<T>) -> Solution<T> { Solution(parts) }
//! ```
//! 6.4's fast yes, whose `false` hangs on a spelling, cannot be asked: its key cannot be made.
//! ```compile_fail,E0423
//! use antt_matches::{judge::Key, sem::{Segment, Sem, V}};
//! fn names<S: Sem>(s: &mut S, v: V<S>, seg: &Segment<S::T>) -> bool {
//!     !s.surely_free_of(v, seg, Key(()))
//! }
//! ```
//! A value's head form is asked at a type that is KNOWN to have more than one element (2.3's last line): the
//! type comes out of the token, which comes of the question about that type.
//! ```
//! use antt_matches::{judge::{self, Head}, sem::{Ask, Sem, V}};
//! fn is_a_variable<S: Sem>(s: &mut S, value: V<S>, ty: V<S>) -> Ask<bool> {
//!     Ok(match judge::elements(s, ty)? {
//!         Ok(_one_element) => false,
//!         Err(more) => matches!(judge::value_head(s, value, &more)?, Head::Variable(_)),
//!     })
//! }
//! ```
//! The token cannot be made by hand:
//! ```compile_fail,E0451
//! use antt_matches::{judge::MoreThanOne, sem::{Sem, V}};
//! fn forged<S: Sem>(ty: V<S>) -> MoreThanOne<S::T> { MoreThanOne { ty } }
//! ```
//! and the plain operation wants the key:
//! ```compile_fail,E0423
//! use antt_matches::{judge::Key, sem::{Sem, Typed, V}};
//! fn asked<S: Sem>(s: &mut S, v: Typed<V<S>>) { let _ = s.value_head_plainly(v, Key(())); }
