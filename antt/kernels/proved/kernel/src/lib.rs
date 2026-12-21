

















































        crate::advice::refuse($kind);
        panic!()
        T, aux, closed, has_params, kid, lasting, len, loose, marks, mask, none, same, tag, top,
        weight,
    ($kind:expr) => {{
    clippy::implicit_saturating_sub,
    clippy::len_zero,
    clippy::manual_checked_ops,
    clippy::manual_clear,
    clippy::manual_is_multiple_of,
    clippy::manual_range_contains,
    clippy::manual_range_patterns,
    clippy::ptr_arg,
    clippy::vec_init_then_push
    pub use crate::env::*;
    pub use crate::globals::G;
    pub use crate::machine::*;
    pub use crate::tag::*;
    pub use crate::{advice, knot};
    pub use store::{
    };
    }};
#![allow(
#![forbid(unsafe_code)]
)]
// Clippy's advice here is a slice or a method of std. The proof is written over the vectors and the plain operations.
// Copyright 2026 Anthropic PBC
// Each module calls only those above it, or goes through knot. The empty lines keep rustfmt from sorting them.
// SPDX-License-Identifier: Apache-2.0
//! The rules of the proved kernel, in the Rust that Charon and Aeneas translate (docs/kernel/proved.md).
/// Refuses, with one of the kinds of tag.rs.
extern crate antt_proved_store as store;
extern crate antt_proved_wide as wide;
macro_rules! no {
pub mod admit;
pub mod advice;
pub mod bind;
pub mod chars;
pub mod check;
pub mod check_cube;
pub mod check_data;
pub mod check_open;
pub mod code;
pub mod codes;
pub mod cof;
pub mod conv;
pub mod conv_base;
pub mod conv_cube;
pub mod conv_rules;
pub mod cube;
pub mod data;
pub mod decl;
pub mod declare;
pub mod derive;
pub mod env;
pub mod eval;
pub mod globals;
pub mod iota;
pub mod kan;
pub mod kan_data;
pub mod kan_type;
pub mod knot;
pub mod laws;
pub mod level;
pub mod line;
pub mod load;
pub mod lower;
pub mod machine;
pub mod native;
pub mod numeral;
pub mod open_data;
pub mod open_text;
pub mod packed;
pub mod prelude {
pub mod rewrite;
pub mod scope;
pub mod shape;
pub mod tag;
pub mod twins;
pub mod type_of;
pub mod wire;
}
}
