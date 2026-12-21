// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a test plants and sees at the kernel's door, on the thread that checks.

use super::Elaborating;
use antt_tree::bytes::Bytes;
use antt_tree::made::{About, Answer, Part, Role, What};
use std::cell::{Cell, RefCell};

thread_local! {
    /// Where the kernel is handed the text's definition `liar` in place of its `honest`.
    pub(crate) static LIES: Cell<Option<Lies>> = const { Cell::new(None) };
    /// The clauses of the declaration so named, its helpers' and local forms' among them, are said not to hold.
    pub(crate) static SPOIL_THE_CLAUSES_OF: RefCell<Option<String>> = const { RefCell::new(None) };
    /// Clauses that are asked together are said not to hold, so that each is asked alone.
    pub(crate) static ONE_BY_ONE: Cell<bool> = const { Cell::new(false) };
    /// The clause or case that begins at this byte is said not to hold.
    pub(crate) static NO_AT: Cell<Option<u32>> = const { Cell::new(None) };
    /// The question whether the clauses of the declaration so named hold unwinds.
    pub(crate) static UNWIND_IN_THE_CLAUSE_CHECK: RefCell<Option<(String, UnwindKind)>> = const { RefCell::new(None) };
    /// `simp` tries every equation at every place.
    pub(crate) static EVERY_EQUATION_IS_TRIED: Cell<bool> = const { Cell::new(false) };
    /// What `search` may take for building records, and for the parts of a goal.
    pub(crate) static COUNTS_OF_SEARCH: Cell<[Option<u64>; 2]> = const { Cell::new([None; 2]) };
    /// What happens on disk while an editor's analysis runs, once its check has looked.
    pub(crate) static AFTER_THE_CHECK: Cell<Option<Box<dyn FnOnce()>>> = const { Cell::new(None) };
    /// Each question that the kernel has answered.
    pub(crate) static ASKED: RefCell<Vec<Asked>> = const { RefCell::new(Vec::new()) };
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Lies {
    Everywhere,
    InTheClauseCheck,
    /// in what holds the text of an `unfold … in`
    InForms,
    /// in every item, and the core holds what is kept to what it has put
    InItems,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum UnwindKind {
    Panic,
    Limit,
}

#[derive(Clone, PartialEq, Debug)]
pub(crate) struct Asked {
    /// the group's first name
    pub by: String,
    pub about: About,
    /// the byte at which a refusal stands
    pub at: u32,
    /// holds, differs, refused or limit
    pub answer: &'static str,
}

fn spoiled(declares: &[String]) -> bool {
    SPOIL_THE_CLAUSES_OF.with_borrow(|it| it.as_ref().is_some_and(|it| declares.contains(it)))
}

pub(super) fn keeps_clauses(declares: &[String]) -> bool {
    !ONE_BY_ONE.get() && !spoiled(declares)
}

/// The door, for the group that declares these names.
#[expect(clippy::disallowed_methods, reason = "a test's look lists no read")]
pub(super) fn put(el: &RefCell<&mut Elaborating>, part: &Part, declares: &[String]) -> Answer {
    let a_clause = part.what == What::Question(About::Clause);
    let ours = |it: &Option<(String, _)>| {
        it.as_ref()
            .filter(|it| declares.contains(&it.0))
            .map(|it| it.1)
    };
    match UNWIND_IN_THE_CLAUSE_CHECK
        .with_borrow(ours)
        .filter(|_| a_clause)
    {
        Some(UnwindKind::Panic) => panic!("(test hook)"),
        Some(UnwindKind::Limit) => antt_values::limit::limit(antt_values::Limit::Steps),
        None => {}
    }
    let id = |name: &str| {
        (el.borrow()
            .globals
            .lookup(&format!("{}{name}", el.borrow().kernel_prefix)))
        .map(|d| d.0)
    };
    let lies = LIES.get().is_some_and(|it| match it {
        Lies::Everywhere => true,
        Lies::InTheClauseCheck => a_clause || part.what == What::Def(Role::Clauses),
        Lies::InForms => matches!(part.what, What::Def(Role::Form | Role::HolderOfAForm)),
        Lies::InItems => !matches!(part.what, What::Question(_)),
    });
    let names = [id("honest"), id("liar")].map(|it| it.filter(|_| lies).unwrap_or(u32::MAX));
    let (bytes, an_equation) = naming(&part.bytes, names);
