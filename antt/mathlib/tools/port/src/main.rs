// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Translates Lean's compiled terms to AnTT.
//!   tr seal DUMP OUT BASE       finds casts (seal.rs)
//!   tr run DUMP OUT BASE …      writes drafts (run.rs)
//!   tr marks DUMP, tr update DUMP MARKS   what a newer Mathlib changes (update.rs)
//! The environment:
//!   inputs   TR_SEAL (the files of 'tr seal'; seal and run need it); TR_OV, TR_EXT, TR_REFOLD, TR_MADE (further dumps);
//!            TR_NAMES, TR_CASTS, TR_NOINST, TR_REPAIR (tables); TR_LIB, TR_LIB_NAMES (a library to translate over)
//!   seal     TR_WRAPS, TR_BOXED, TR_NAMED
//!   run      TR_EXACT (no readable text), TR_NOPROOF (holes for proofs), TR_HELD and TR_SIGS (sigs.rs),
//!            TR_OWN_OUT and TR_OPEN_OUT (write a list of definitions that unfold, and stop)
//!   limits   TR_THREADS, TR_SECS, TR_STACK_MB, TR_BIG
//!   tools    TR_LOG=arith,clauses,dec,fail,fold,paths,rule,seal; TR_LIST=carriers|synonyms
