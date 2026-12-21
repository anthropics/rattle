// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The call's list: facts, records and sums are at hand; functions are read as rules and lemmas when they are first wanted.

use super::Call;
use super::hand::{Id, Is, stands, unknown};
use super::proof::Node as Pn;
use super::rules::{Given, Lemma};
use super::solve::From;
use super::told;
use crate::fields::Missed;
use crate::list::{Entry, Function, Head, Is as Names, Read};
use crate::no::{Class, No, Part, Res};
use crate::rules::quoted;
use antt_tree::Place;
use antt_tree::call::For;
use antt_tree::finding::Kind;
use antt_tree::syntax::TmId;
use antt_values::{Node, Tm, Val};
use std::rc::Rc;

const AT_FAULT: u8 = antt_tree::call::No::AT_FAULT;

pub struct Listed {
    pub at: Place,
    pub text: Option<TmId>,
    by_a_set: bool,
    is: Form,
    function: Option<Function>,
    item: Option<Id>,
    lemma: Option<Rc<Lemma>>,
}

enum Form {
    Definition(Head),
    Constructor(Head),
    Term(Read),
    /// search's; or a term that is passed over, since its type is open
    Function,
}

impl Call<'_, '_, '_> {
    pub fn take_the_list(&mut self, all: Vec<Entry>) -> Res {
        for it in all {
            let (at, by_a_set) = (it.at, it.by.is_some());
            let named = |head| match self.tc.definition(&head) {
                Some(_) => Form::Definition(head),
                None => Form::Constructor(head),
            };
            let forms = match it.is {
                Names::Name(heads) => heads.into_iter().map(named).collect(),
                Names::Where(_, Some(read)) | Names::Where(read, None) | Names::Term(read) => {
                    vec![Form::Term(read)]
                }
            };
            for is in forms {
                let (function, item, lemma) = Default::default();
                self.list.push(Listed {
                    at,
                    text: Some(it.text),
                    by_a_set,
                    is,
                    function,
                    item,
                    lemma,
                });
                self.lay_by(self.list.len() - 1)?;
            }
        }
        Ok(())
    }

    /// A term with no level to find is at hand. A name whose type shows that it has variables is left for later.
    fn lay_by(&mut self, k: usize) -> Res {
        let cx = self.cx;
        if let Form::Definition(head) = &self.list[k].is {
            let d = self.tc.definition(head).expect("a definition").0;
            let (ty, given) = (self.tc.m.type_text(d), head.args.len());
            let m = &*self.tc.m;
            let cod = |&t: &Tm| {
                if let Node::Pi(_, it) = m.node(t) {
                    Some(it)
                } else {
                    None
                }
            };
            let rest = std::iter::successors(Some(ty), cod).nth(given + 1);
            if rest.is_some_and(|t| m.terms.mentions(t, 0, 1)) {
                return Ok(());
            }
        }
        let Some(f) = self.function(k) else {
            // (a name that was not admitted has no type, and the core says so)
            let (kind, at) = (Kind::DependsOnUnadmitted, self.list[k].at);
            return match self.list[k].is {
                Form::Constructor(_) => Ok(()),
                _ => Err(No::new(kind, Class::EntryUnusable, "", at)),
            };
        };
        if let Form::Term(read) = &self.list[k].is {
            let text = read.text;
            let (term, ty) = self.tc.at_level_0(cx, (f.term, f.ty), &f.levels);
            if self.tc.m.terms.var(term).is_none() {
                self.tc.dropped_unless_kept(text, term, ty);
            }
        }
        // (what the entry's own text leaves open in its type is no hypothesis to pass over)
        let (open, mut all) = (unknown(self.tc, cx, f.ty), Vec::new());
        if self.tc.determined(cx, f.ty).is_err() {
            (self.tc.m).every_open(f.ty, &mut Default::default(), &mut all);
        }
        let own = |&it: &_| {
            !matches!(
                stands(self.tc, it),
                Some(For::Argument | For::Instance | For::Hole) | None
            )
        };
        if let Some(waits) = all.into_iter().find(own) {
            let what = (f.ty, "this entry's type", self.list[k].at);
            return Err(told::not_determined(self.tc, what, waits));
        }
        if let (Some(text), true) = (self.list[k].text, open.is_some()) {
            self.tc.tells_of_an_open_entry(self.list[k].at, text, f.ty);
            (self.list[k].is, self.list[k].function) = (Form::Function, None);
        } else if f.levels.is_empty() {
            let value = self.tc.m.later_in(cx.env, f.term);
            let (proof, ty) = (self.pf(Pn::Tm(f.term, cx.depth)), f.ty);
            let it = self.item(cx, Given { proof, value, ty }, From::AtHand, None);
            self.is_no_function_at_hand(it);
            self.hand.listed.push(it);
            self.list[k].item = Some(it);
        }
        Ok(())
