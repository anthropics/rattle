// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The call's list: which entries are lemmas, and which are facts.

use super::{ForASearch, told};
use crate::lemma::Lemma;
use crate::list::{Entry, Function, Head, Is};
use crate::written::{How, Written};
use crate::{Res, Tc};
use antt_tree::syntax::TmId;
use antt_values::{Cx, Node, Tm, Val, View};

/// The steps in which to write a type out.
const A_LOOK: u64 = 5_000;

#[derive(Clone)]
pub struct Listed {
    pub text: Option<TmId>,
    pub by_a_set: bool,
    /// a bare name, of a definition or a constructor
    pub bare: bool,
    /// a bare name of a function, which `grind` reads when it is first wanted; any other entry is a fact
    pub is_a_lemma: bool,
    /// for `Tc::lemma_term`
    pub head: Lemma,
    /// with its own levels at pattern levels
    pub function: Function,
    /// the entry at what the look-up finds for all its variables, with its type
    pub filled: Option<(Tm, Val)>,
}

impl Listed {
    /// An entry that no text has written.
    pub fn a_term(head: Lemma, function: Function) -> Listed {
        let (by_a_set, bare, is_a_lemma, text, filled) = Default::default();
        Listed {
            text,
            by_a_set,
            bare,
            is_a_lemma,
            head,
            function,
            filled,
        }
    }
}

/// Reads the entries that are not members of `arith`.
pub fn read(tc: &mut Tc, all: Vec<Entry>, ground: bool) -> Res<Vec<Listed>> {
    let (mut list, cx) = (Vec::new(), tc.cx);
    for it in all {
        if it.back {
            return Err(told::mark_on_an_entry(&it, ground));
        }
        let (at, text, by_a_set) = (it.at, Some(it.text), it.by.is_some());
        let mut read = Vec::new();
        match it.is {
            Is::Name(heads) => {
                for head in heads {
                    if let Some((d, _)) = tc.definition(&head) {
                        let function = tc
                            .named_function(&head)
                            .ok_or_else(|| told::not_admitted(at))?;
                        read.push((true, Lemma::Def(head, d), function));
                    } else if builds_a_family(tc, &head) {
                        read.extend(
                            (tc.con_function(&head)).map(|it| (true, Lemma::Con(head), it)),
                        );
                    }
                }
            }
            Is::Where(_, Some(term)) | Is::Where(term, None) | Is::Term(term) => {
                let f = tc.function(&term);
                if let Some(open) = tc.first_open(cx, f.ty).or(tc.m.first_in_term(f.term)) {
                    let it = (f.term, "this entry", at);
                    return Err(told::not_determined(tc, it, open, ground));
                }
                let (at_0, ty) = tc.at_level_0(cx, (f.term, f.ty), &f.levels);
                if tc.m.terms.var(at_0).is_none() {
                    tc.dropped_unless_kept(term.text, at_0, ty);
                }
                // (a constructor that lacks its fields is passed over, as its bare name is)
                let point = tc.a_plain_point(term.text, term.term);
                if ground || point.is_none_or(|it| it.2 == 0) {
                    read.push((false, Lemma::Term(f.term), f));
                }
            }
        }
        for (bare, head, function) in read {
            // (sets overlap)
            if bare && by_a_set && list.iter().any(|it: &Listed| it.bare && it.head == head) {
                continue;
            }
            let filled = filled(tc, cx, &function);
            let is_a_function = bare && tc.term_pi(function.ty).is_some();
            if ground && is_a_function && filled.is_none() && has_a_variable(tc, &head, function.ty)
            {
                return Err(told::lemma_in_the_list(it.whole, at));
            }
