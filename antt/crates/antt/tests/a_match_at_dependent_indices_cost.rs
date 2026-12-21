// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cost guard: a match at a family with many indices whose types name one earlier index. Each is carried along that index's equation alone (matches §9.2).
//! Carried along all the earlier equations, the cost triples with each index.

use antt_elab::session::{Status, check_file};

fn steps(indices: usize, stack: antt_terms::StackBudget) -> u64 {
    let each = |one: &dyn Fn(usize) -> String| (0..indices).map(one).collect::<String>();
    let (types, binders) = (
        each(&|_| " Fin n →".into()),
        each(&|k| format!(" (i{k} : Fin n)")),
    );
    let (names, next) = (
        each(&|k| format!(" i{k}")),
        each(&|k| format!(" (fs i{k})")),
    );
    let (firsts, blanks) = (each(&|_| " fz".into()), each(&|_| " _".into()));
    let text = format!(
        "data N : Type 0 where\n  z : N\n  s : N → N\n\
