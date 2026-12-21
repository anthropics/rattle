










                            (tc.con_function(&head)).map(|it| (true, Lemma::Con(head), it)),
                            .named_function(&head)
                            .ok_or_else(|| told::not_admitted(at))?;
                        );
                        let function = tc
                        read.extend(
                        read.push((true, Lemma::Def(head, d), function));
                    if let Some((d, _)) = tc.definition(&head) {
                    let it = (f.term, "this entry", at);
                    read.push((false, Lemma::Term(f.term), f));
                    return Err(told::not_determined(tc, it, open, ground));
                    tc.dropped_unless_kept(term.text, at_0, ty);
                    }
                    } else if builds_a_family(tc, &head) {
                // (a constructor that lacks its fields is passed over, as its bare name is)
                bare,
                by_a_set,
                continue;
                filled,
                for head in heads {
                function,
                head,
                if ground || point.is_none_or(|it| it.2 == 0) {
                if let Some(open) = tc.first_open(cx, f.ty).or(tc.m.first_in_term(f.term)) {
                if tc.m.terms.var(at_0).is_none() {
                is_a_lemma,
                let (at_0, ty) = tc.at_level_0(cx, (f.term, f.ty), &f.levels);
                let f = tc.function(&term);
                let point = tc.a_plain_point(term.text, term.term);
                return Err(told::lemma_in_the_list(it.whole, at));
                text,
                }
                }
                }
                }
            // (sets overlap)
            bare,
            bare,
            break;
            by_a_set,
            by_a_set: false,
            continue;
            filled,
            filled: filled(tc, cx, &function),
            function,
            function,
            head,
            head: head.clone(),
            if bare && by_a_set && list.iter().any(|it: &Listed| it.bare && it.head == head) {
            if ground && is_a_function && filled.is_none() && has_a_variable(tc, &head, function.ty)
            in_brackets: in_brackets.to_vec(),
            Is::Name(heads) => {
            Is::Where(_, Some(term)) | Is::Where(term, None) | Is::Term(term) => {
            is_a_lemma,
            is_a_lemma: bare && tc.term_pi(*ty).is_some(),
            let filled = filled(tc, cx, &function);
            let is_a_function = bare && tc.term_pi(function.ty).is_some();
            let is_a_lemma = is_a_function && !ground;
            levels,
            list.push(Listed {
            return Err(told::mark_on_an_entry(&it, ground));
            return true;
            term,
            text,
            text: *text,
            ty: *ty,
            {
            }
            }
            }
            }
            });
        (inner, rest) = (more, tc.m.pi_cod(pi, x));
        (term, ty) = (tc.app(term, &[arg]), tc.m.pi_cod(pi, found));
        _ => None,
        data.cons.iter().all(|it| it.dims == 0) && !data.info().plain
        for (bare, head, function) in read {
        if data && tc.mentions_its_variable(pi) && is_named_after(tc, cx, ty, k) {
        if it.back {
        if matches!(head, Lemma::Con(head) if !builds_a_family(tc, head)) {
        let (at, text, by_a_set) = (it.at, Some(it.text), it.by.is_some());
        let (by_a_set, bare, is_a_lemma, text, filled) = Default::default();
        let (dom, pi) = tc.term_pi(ty)?;
        let (more, x) = tc.m.assume(inner, dom);
        let arg = tc.m.quote_at(cx, found, dom);
        let bare = !matches!(head, Lemma::Term(_));
        let data = matches!(tc.m.view(head), View::Data(d, ..) if tc.m.data(d).info().plain);
        let data = tc.m.con_of(c).1;
        let found = tc.look_up(cx, dom)?;
        let function = Function {
        let head = tc.m.force(dom);
        let levels = Vec::from_iter((0..*levels as u32).map(|j| tc.pattern_level(j)));
        let mut read = Vec::new();
        let own = Vec::from_iter(levels.iter().map(|&p| tc.m.level_param(p)));
        let Some((dom, pi)) = tc.term_pi(rest) else {
        let term = tc.lemma_term(head, cx.depth, &own);
        list.push(Listed {
        Listed {
        match it.is {
        Node::Pi(_, end) => Some(end),
        return true;
        }
        }
        }
        }
        }
        }
        });
        };
        };
    (!tc.premises(cx, ty, &[]).contains(&false)).then_some((term, ty))
    /// a bare name of a function, which `grind` reads when it is first wanted; any other entry is a fact
    /// a bare name, of a definition or a constructor
    /// An entry that no text has written.
    /// for `Tc::lemma_term`
    /// the entry at what the look-up finds for all its variables, with its type
    /// with its own levels at pattern levels
    after.is_none_or(|t| tc.m.terms.mentions(t, 0, 1))
    f.in_brackets.first().copied()?.then_some(())?;
    false
    for (head, in_brackets, ty, levels, text) in all {
    for _ in f.in_brackets.iter().take_while(|&&it| it) {
    for it in all {
    for k in 0..premises.len() {
    if premises.contains(&false) {
    let (cx, premises) = (tc.cx, tc.premises_of(head, ty, &[]));
    let (mut inner, mut rest) = (cx, ty);
    let (mut list, cx) = (Vec::new(), tc.cx);
    let (mut term, mut ty) = tc.at_level_0(cx, (f.term, f.ty), &f.levels);
    let after = std::iter::successors(whole, |&t| end(t)).nth(k + 1);
    let end = |t| match tc.m.node(t) {
    let mut list = Vec::new();
    let whole = tc.a_look(A_LOOK, written);
    let written = |tc: &mut Tc| Written::default().of(tc, cx, (ty, Val::NONE), How::Folded);
    list
    Ok(list)
    pub bare: bool,
    pub by_a_set: bool,
    pub filled: Option<(Tm, Val)>,
    pub fn a_term(head: Lemma, function: Function) -> Listed {
    pub function: Function,
    pub head: Lemma,
    pub is_a_lemma: bool,
    pub text: Option<TmId>,
    tc.constructor(head).is_some_and(|c| {
    }
    }
    }
    }
    }
    }
    })
    };
#[derive(Clone)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The call's list: which entries are lemmas, and which are facts.
/// A constructor of a type with indices and no path constructor.
/// Reads the entries that are not members of `arith`.
/// Something depends on an argument, or a datum is named after it, though by a call that drops it.
/// The function at what the look-up finds, if its variables come first and all stand in `⦃ ⦄`.
/// The functions of `search`'s list, for a goal of `cx`.
/// The steps in which to write a type out.
/// Whether the function type names argument `k` once redexes are gone, with calls as they are written. In doubt it does.
const A_LOOK: u64 = 5_000;
fn builds_a_family(tc: &mut Tc, head: &Head) -> bool {
fn filled(tc: &mut Tc, cx: Cx, f: &Function) -> Option<(Tm, Val)> {
fn has_a_variable(tc: &mut Tc, head: &Lemma, ty: Val) -> bool {
impl Listed {
pub fn is_named_after(tc: &mut Tc, cx: Cx, ty: Val, k: usize) -> bool {
pub fn of_a_search(tc: &mut Tc, cx: Cx, all: &[ForASearch]) -> Vec<Listed> {
pub fn read(tc: &mut Tc, all: Vec<Entry>, ground: bool) -> Res<Vec<Listed>> {
pub struct Listed {
use antt_tree::syntax::TmId;
use antt_values::{Cx, Node, Tm, Val, View};
use crate::lemma::Lemma;
use crate::list::{Entry, Function, Head, Is};
use crate::written::{How, Written};
use crate::{Res, Tc};
use super::{ForASearch, told};
}
}
}
}
}
}
}
}
