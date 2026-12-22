















                            .note(at, "omega-does-not-read-this-entry", Vec::new());
                        "@more",
                        crate::rw::to_compute_with(self.list[k].text.zip(d)),
                        let at = self.list[k].at;
                        self.tc
                    );
                    .and_then(|_| self.tc.con_function(head)),
                    .constructor(head)
                    .tc
                    at,
                    by_a_set,
                    function,
                    if !self.list[k].by_a_set && self.is_unread(k) {
                    is,
                    item,
                    lemma,
                    let d = self.tc.definition(head).map(|it| it.0);
                    no = no.with(
                    no.class = Class::EntryUnusable;
                    None
                    Some(it)
                    text: Some(it.text),
                    vec![Form::Term(read)]
                    }
                (no.at, no.says_little) = (self.list[k].at, Some(AT_FAULT));
                // (a row goes past a call that cannot use its list)
                _ => Err(No::new(kind, Class::EntryUnusable, "", at)),
                continue;
                Err(no)
                for k in 0..self.list.len() {
                Form::Constructor(_) => Ok(()),
                Form::Constructor(head) => self
                Form::Definition(head) => self.tc.named_function(head),
                Form::Function => None,
                Form::Term(read) => Some(self.tc.function(read)),
                if let Form::Definition(head) = &self.list[k].is {
                if let Node::Pi(_, it) = m.node(t) {
                if self.tc.stands.tried || self.tc.stands.in_a_try {
                let (function, item, lemma) = Default::default();
                let besides = vec![("refusal", Part::No(self.entry_not_read(k)))];
                let mut no = no.with("@more", Part::Form("besides", besides));
                let shown = Part::Tm(self.cx, term);
                Names::Name(heads) => heads.into_iter().map(named).collect(),
                Names::Where(_, Some(read)) | Names::Where(read, None) | Names::Term(read) => {
                None => Form::Constructor(head),
                return No::not_determined(self.list[k].at, shown, "this entry").about(open);
                return Ok(());
                return Ok(proof);
                self.lay_by(self.list.len() - 1)?;
                self.list.push(Listed {
                self.tc.dropped_unless_kept(text, term, ty);
                Some(_) => Form::Definition(head),
                Some(For::Argument | For::Instance | For::Hole) | None
                stands(self.tc, it),
                }
                }
                }
                }
                }
                } else {
                });
            !matches!(
            (_, Some(&k)) => {
            (self.list[k].is, self.list[k].function) = (Form::Function, None);
            (self.tc.m).every_open(f.ty, &mut Default::default(), &mut all);
            (Some(&k), _) => Err(self.term_not_read(k)),
            )
            .item
            .map(|it| self.walked(self.cx, &[it], true));
            // (a name that was not admitted has no type, and the core says so)
            _ => Err(no),
            at: self.tc.at,
            by_a_set: true,
            Err(no) => return Err(no),
            Err(no) if no.looked() || no.code == told::NOT_READ => no,
            for is in forms {
            function: Some(it),
            if let Some(open) = self.tc.m.first_in_term(term) {
            if rest.is_some_and(|t| m.terms.mentions(t, 0, 1)) {
            if self.is_open(self.cx, [ty, value]) {
            if self.tc.m.terms.var(term).is_none() {
            is: Form::Function,
            item: None,
            lemma: None,
            let (at, by_a_set) = (it.at, it.by.is_some());
            let (kind, at) = (Kind::DependsOnUnadmitted, self.list[k].at);
            let (proof, ty) = (self.pf(Pn::Tm(f.term, cx.depth)), f.ty);
            let (term, ty) = self.tc.at_level_0(cx, (f.term, f.ty), &f.levels);
            let (ty, given) = (self.tc.m.type_text(d), head.args.len());
            let cod = |&t: &Tm| {
            let d = self.tc.definition(head).expect("a definition").0;
            let f = may.then(|| self.function(k)).flatten();
            let forms = match it.is {
            let it = self.item(cx, Given { proof, value, ty }, From::AtHand, None);
            let it = self.item(self.cx, Given { proof, value, ty }, From::AtHand, None);
            let m = &*self.tc.m;
            let may = (self.list[k].item).is_none_or(|it| self.hand.items[it].is == Is::Function);
            let named = |head| match self.tc.definition(&head) {
            let proof = self.pf(Pn::Val(value));
            let rest = std::iter::successors(Some(ty), cod).nth(given + 1);
            let term = self.tc.opened(read).term;
            let text = read.text;
            let value = self.tc.m.later_in(cx.env, f.term);
            let what = (f.ty, "this entry's type", self.list[k].at);
            Ok(proof) => {
            return Err(told::not_determined(self.tc, what, waits));
            return false;
            return known.clone();
            return match self.list[k].is {
            return Rc::default();
            self.hand.listed.push(it);
            self.hand.listed.push(it);
            self.is_no_function_at_hand(it);
            self.list[k].function = match &it.is {
            self.list[k].item = Some(it);
            self.list[k].lemma = f.and_then(|f| self.lemma(self.cx, f, false));
            self.tc.tells_of_an_open_entry(self.list[k].at, text, f.ty);
            text: None,
            }
            }
            }
            }
            }
            }
            }
            };
            };
            };
            };
            };
        // (what the entry's own text leaves open in its type is no hypothesis to pass over)
        for &(value, ty) in all {
        for it in all {
        for k in 0..self.list.len() {
        if !self.later.by_lemmas {
        if it.function.is_none() {
        if let (Some(text), true) = (self.list[k].text, open.is_some()) {
        if let Form::Definition(head) = &self.list[k].is {
        if let Form::Term(read @ Read { levels: 1.., .. }) = &self.list[k].is {
        if let Form::Term(read) = &self.list[k].is {
        if let Some(waits) = all.into_iter().find(own) {
        if self.list[k].item.is_some_and(stated) {
        if self.tc.determined(cx, f.ty).is_err() {
        it.lemma.is_none() && it.function.is_some() && it.item.is_none_or(|it| !self.serves(it))
        let (open, mut all) = (unknown(self.tc, cx, f.ty), Vec::new());
        let a_term = |k: &&usize| matches!(self.list[**k].is, Form::Term(_));
        let all = self.list.iter().filter_map(|it| it.lemma.clone());
        let cx = self.cx;
        let is = |it: &&Listed| it.lemma.as_ref().is_some_and(|it| it.number == lemma);
        let it = &self.list[k];
        let it = &self.list[k];
        let listed = |it| Listed {
        let no = match done {
        let own = |&it: &_| {
        let Some(f) = self.function(k) else {
        let stated = |it: Id| matches!(self.hand.items[it].is, Is::Stated(_));
        let unread = Vec::from_iter((0..self.list.len()).filter(|&k| self.is_unread(k)));
        let walked = self.list[k]
        match (unread.iter().find(a_term), unread.first()) {
        Ok(())
        Ok(())
        self.asks_the_rules_again();
        self.entry_not_read(k)
        self.list.extend(all.into_iter().map(listed));
        self.list.iter().find(is)?.text.map(quoted)
        self.list[k].function.clone()
        self.listed.insert(all.collect()).clone()
        self.listed_lemmas();
        walked.map_or(Missed::default(), |it| it.missed.clone())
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
        }
        }
        } else if f.levels.is_empty() {
        } else if let Some(known) = &self.listed {
        };
        };
        };
        };
    /// A term with no level to find is at hand. A name whose type shows that it has variables is left for later.
    /// An entry that is not read stops no proof. If there is none, a term that is not read is the refusal, and a name follows the reason.
    /// None in search's first question.
    /// One that leaves a level which nothing shows is not determined.
    /// search's; or a term that is passed over, since its type is open
    by_a_set: bool,
    Constructor(Head),
    Definition(Head),
    fn is_unread(&mut self, k: usize) -> bool {
    fn lay_by(&mut self, k: usize) -> Res {
    fn term_not_read(&mut self, k: usize) -> Box<No> {
    Function,
    function: Option<Function>,
    is: Form,
    item: Option<Id>,
    lemma: Option<Rc<Lemma>>,
    pub at: Place,
    pub fn entry_of(&self, lemma: u32) -> Option<Part> {
    pub fn function(&mut self, k: usize) -> Option<Function> {
    pub fn listed_lemmas(&mut self) -> Rc<[Rc<Lemma>]> {
    pub fn missed_in(&mut self, k: usize) -> Missed {
    pub fn take_functions(&mut self, all: Vec<Function>) {
    pub fn take_the_list(&mut self, all: Vec<Entry>) -> Res {
    pub fn take_values(&mut self, all: &[(Val, Val)]) {
    pub fn with_what_is_unread(&mut self, done: Res<Tm>) -> Res<Tm> {
    pub text: Option<TmId>,
    Term(Read),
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
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The call's list: facts, records and sums are at hand; functions are read as rules and lemmas when they are first wanted.
const AT_FAULT: u8 = antt_tree::call::No::AT_FAULT;
enum Form {
impl Call<'_, '_, '_> {
pub struct Listed {
use antt_tree::call::For;
use antt_tree::finding::Kind;
use antt_tree::Place;
use antt_tree::syntax::TmId;
use antt_values::{Node, Tm, Val};
use crate::fields::Missed;
use crate::list::{Entry, Function, Head, Is as Names, Read};
use crate::no::{Class, No, Part, Res};
use crate::rules::quoted;
use std::rc::Rc;
use super::Call;
use super::hand::{Id, Is, stands, unknown};
use super::proof::Node as Pn;
use super::rules::{Given, Lemma};
use super::solve::From;
use super::told;
}
}
}
