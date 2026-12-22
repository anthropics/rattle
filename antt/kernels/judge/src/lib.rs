



#![deny(unsafe_code)]
#[allow(unsafe_code)]
#[cfg(antt_lower_at_once)]
#[cfg(panic = "abort")]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A kernel for finished terms, which answers yes or no.
compile_error!("a limit unwinds to the door: antt-judge needs panic = \"unwind\"");
mod audit;
mod bind;
mod check;
mod close;
mod code;
mod cof;
mod conv;
mod cube;
mod data;
mod door;
mod eval;
mod force;
mod globals;
mod hash;
mod held;
mod kan;
mod level;
mod limit;
mod load;
mod machine;
mod native;
mod raw;
mod reads;
mod run;
mod shape;
mod subst;
mod term;
mod text;
mod value;
pub use door::{Door, Kernel};
pub use native::operations;
