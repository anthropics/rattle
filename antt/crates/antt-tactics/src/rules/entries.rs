























                    self.out.listed[first].by = None;
                // (what it fills is owed to the name that the list writes)
                false
                given.inspect(|&n| self.out.givens[n].entry = Some(k));
                if self.kept.is_some() {
                it.local(tc, [bare, term.as_ref().unwrap_or(bare)], (k, entry))?
                None
                self.out.opened.extend((holder != d).then_some(holder));
                self.out.opened.push(d);
                self.out.roles[k].opens = Some(d);
                self.out.roles[k].shut = Some(no);
                self.take(&it, k, false, A_FACT_ALONE);
                true
                }
            "simp-entry-lies-over-a-line-that-varies",
            "simp-side-to-find-is-a-bare-variable",
            (_, true) if other.is_some() => had,
            (None, _) => self.at_hand(tc, &it, (k, entry.back), true, had),
            (Some(_), true) => {
            (Some(d), false) => self.definition(tc, (&it, d), (k, entry), had),
            ..Role::default()
            .with("entry", self.out.listed[k].part());
            _ => &[],
            by: entry.by,
            end,
            Err(no) => {
            f,
            first: k,
            heads: heads.to_vec(),
            if entry.by.is_none() && !std::mem::replace(&mut roles[first].written, true) {
            Is::Name(heads) => &heads[..],
            Is::Name(heads) => (heads.iter()).try_for_each(|head| it.name(tc, head, (k, entry)))?,
            Is::Term(read) => it.term(tc, read, (k, entry))?,
            Is::Where(bare, term) => {
            item: heads.first().map(|it| it.item),
            kept.push(Unopened::new(lemma, &it.f, entry, back, A_FACT_ALONE));
            Kind::RewriteNeedsPath,
            Kind::RewriteUndetermined,
            laid,
            lemma,
            let lemma = it.lemma.clone();
            let proves = !opens && it.end == End::Neither;
            let proves = it.end == End::Neither;
            let roles = &mut self.out.roles;
            let ty = tc.m.eval_in(tc.cx.env, ty);
            let ty = Written::default().of(tc, tc.cx, (it.f.ty, Val::NONE), How::Folded);
            None => "simp-mark-on-no-equation",
            None => (Lemma::Con(head.clone()), tc.con_function(head)),
            None => no.with("its_type", its.unwrap_or(Part::Absent)),
            Ok(holder) => {
            return a_cube(tc, head, entry.at);
            return given;
            return it;
            return Ok(());
            return Ok(());
            return self.term(tc, term, at);
            return self.term(tc, term, at);
            return self.term(tc, term, at);
            roles[k].first = first;
            Seen::of(tc, it.lemma.clone(), Function { ty, ..it.f.clone() }, true)
            self.out.roles[k].shut = None;
            self.take(&it, at.0, false, A_FACT_ALONE);
            self.take(it, k, back, Taken::Equation { given });
            self.take(it, k, entry.back, Taken::Equation { given });
            self.take(it, k, false, Taken::Fact { given, proves });
            self.take(it, k, false, Taken::Fact { given, proves });
            Some(_) => "search-mark-on-what-ends-in-no-path",
            Some(_) => no,
            Some(d) => (Lemma::Def(head.clone(), d), tc.named_function(head)),
            tc.tells_of_an_open_entry(self.at, entry.text, f.ty);
            whole: entry.whole,
            written: entry.by.is_none(),
            || !any_node(tc.m.terms, it.f.term, &mut Set::default(), local)
            || it.end != End::Neither
            }
            }
            }
            }
            }
        !self.f.levels.is_empty()
        !self.laid.0.is_empty()
        &mut self,
        &mut self,
        (!it.has_a_level()).then_some(())?;
        ("@more", Part::Form("a-where-function-is-no-pair", name))
        (it, d): (&Seen, DefId),
        (k, back): (usize, bool),
        (k, entry): (usize, &Entry),
        ),
        ),
        .with("@more", crate::rw::to_compute_with(named));
        .with("constructor", Part::Item(head.item))
        .with("dimensions", Part::Number(tc.m.con_of(c).2.dims.into()))
        .with("explicit_fields", Part::Number(explicit.count() as i128))
        .with("written", Part::Number(0));
        // (an `↔`, or an axiom that is no function, is not listed for its calls)
        // (one whose body has a hole comes as a blank, and has no calls to open)
        _ => no,
        a_rule: bool,
        anew.filter(|it| it.end == End::Iff).unwrap_or(it)
        at,
        Err(match self.kept {
        given
        given
        given.variable = (tc.m.terms.var(it.f.term)).map(|x| tc.cx.depth - 1 - x);
        given: Option<usize>,
        given: Option<usize>,
        if !at.1.back {
        if !entry.back && (it.is_a_function() || it.has_a_level()) {
        if !entry.back || it.end != End::Neither {
        if !it.is_a_function() {
        if !reads_iff
        if a_fact && a_rule && (it.is_a_function() || it.has_a_level()) {
        if it.end != End::Neither {
        if it.end == End::Iff || given.is_some() && !tc.is_sealed(d) {
        if it.end == End::Path {
        if it.end == End::Path || d.is_none() {
        if let Some((_, first, given)) = again {
        if let Some(kept) = &mut self.kept {
        if rewrites && it.end != End::Neither {
        if self.kept.is_some() {
        if self.kept.is_some() {
        it.out.listed.push(Listed {
        it.out.roles.push(Role {
        it: &Seen,
        kept,
        lemmas: Vec::new(),
        let (lemma, f) = match definition {
        let (other, again) = (same.clone().next(), same.find(|it| it.0 == entry.back));
        let a_fact = !rewrites || !back && it.end != End::Path;
        let a_rule = !matches!(entry.is, Is::Term(_)) || tc.is_a_rule(read, &it.f);
        let anew = tc.a_look(TO_WRITE_A_TYPE, |tc| {
        let code = match self.kept {
        let d = tc.m.terms.def(tc.m.terms.head_of(bare.term)).map(|it| it.0);
        let definition = tc.definition(head).map(|it| it.0);
        let end = End::of(tc, tc.cx, laid.1, reads_iff);
        let f = tc.function(bare);
        let f = tc.function(read);
        let first = *self.terms.entry((f.term, entry.back)).or_insert(k);
        let first = other.filter(|_| !entry.back).map_or(k, |it| it.1);
        let given = given.or_else(|| is_given.then(|| self.given(tc, it, k))?);
        let given = given.or_else(|| self.given(tc, it, k));
        let given = match (definition, self.kept.is_some()) {
        let had = other.and_then(|it| it.2);
        let heads = match &entry.is {
        let is_given = it.end == End::Path || !it.is_a_function();
        let it = Seen::of(tc, lemma, f, self.kept.is_none());
        let it = Seen::of(tc, Lemma::Term(f.term), f, reads_iff);
        let it = Seen::of_a_term(tc, f, self.kept.is_none());
        let it = Seen::of_a_term(tc, f, true);
        let its = (!it.has_a_level()).then(|| Part::says(tc.cx, it.f.ty));
        let laid = tc.open_some(f.ty, &[], usize::MAX);
        let lemma = Unopened::new(it.lemma.clone(), &it.f, entry, back, taken);
        let local = |node: Node| matches!(node, Node::Def(d, _) if tc.locals.contains(&d));
        let met = self.names.entry(head.item).or_default();
        let met = self.names.entry(head.item).or_default();
        let mut given = Given::new(val, it.f.ty, Some(entry));
        let mut same = same.map(|it| (it.1, it.2, it.3));
        let name = vec![("name", Part::Text(it.0.text))];
        let no = No::new(Kind::RewriteNeedsPath, Class::EntryUnusable, code, entry.at)
        let none = || no_equation(tc, items, &out.roles, at);
        let opens = self.opens(tc, d, k);
        let rewrites = self.kept.is_none();
        let same = met.iter().filter(|it| it.0 == *head);
        let Some(f) = f else {
        let val = tc.m.eval_in(tc.cx.env, it.f.term);
        match &entry.is {
        match tc.to_open(d, tc.at) {
        met.push((head.clone(), entry.back, k, given));
        names: Map::default(),
        Ok(())
        Ok(())
        Ok(())
        out: Entries::default(),
        return Err(passed.map_or_else(none, |no| refused(no, &out.listed, at)));
        return Ok(());
        Seen {
        self.at_hand(tc, &it, (first, entry.back), a_rule, None);
        self.keep(&it, first, entry.back);
        self.keep(&it, first, entry.back);
        self.lemmas.push((lemma, it.laid.clone()));
        self.may_be_marked(tc, &it, (k, entry))?;
        self.may_be_marked(tc, &it, (k, entry))?;
        self.may_be_marked(tc, &it, at)?;
        self.out.givens.push(given);
        self.out.opened.extend(d);
        self.out.roles[at.0].a_where_pair = it.end == End::Iff;
        self.out.roles[at.0].opens = d;
        self.out.roles[k].first = first;
        Some(self.out.givens.len() - 1)
        tc.goes_to_the_kernel(entry.text, &f);
        tc: &mut Tc,
        tc: &mut Tc,
        terms: Map::default(),
        Unfit::Bare(_) | Unfit::Unshown(..) => (
        Unfit::Bare(is) => no.with("entry_is", Part::Word(is)),
        Unfit::LineVaries => (
        Unfit::NoEnds => (Kind::RewriteNeedsPath, "simp-entry-shows-not-both-ends"),
        written.find_map(|(entry, role)| Some((entry.text, tc.definition(role.heads.first()?)?.0)));
        {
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
        }
        }
        }
        }
        }
        })
        });
        });
        });
        };
        };
        };
        };
        };
    (out.equations, out.facts, passed) = all.map_err(|no| refused(no, &out.listed, at))?;
    ) -> Option<usize> {
    ) -> Option<usize> {
    /// none for `simp`
    /// Of a term. The type of a `where` function is handed over as it was elaborated, which may hide a pair of functions behind a redex.
    /// Refuses `←` on what cannot be turned around.
    /// Takes a constructor or a term, and gives its number among the givens. `a_rule`: it may be a fact.
    /// The bare name of a `where` function, read as the function itself and as a term.
    /// the first entry of each term and mark
    /// the names met: each head with its mark, its entry, and its number among the givens
    /// The same for a definition's name in a list of `simp`'s.
    at: Place,
    at: Place,
    at_need: bool,
    end: End,
    Err(no)
    f: Function,
    fn at_hand(
    fn definition(
    fn given(&mut self, tc: &mut Tc, it: &Seen, entry: usize) -> Option<usize> {
    fn has_a_level(&self) -> bool {
    fn is_a_function(&self) -> bool {
    fn keep(&mut self, it: &Seen, entry: usize, back: bool) {
    fn local(&mut self, tc: &mut Tc, [bare, term]: [&Read; 2], at: (usize, &Entry)) -> Res {
    fn may_be_marked(&self, tc: &Tc, it: &Seen, (k, entry): (usize, &Entry)) -> Res {
    fn name(&mut self, tc: &mut Tc, head: &Head, (k, entry): (usize, &Entry)) -> Res {
    fn of(tc: &mut Tc, lemma: Lemma, f: Function, reads_iff: bool) -> Seen {
    fn of_a_term(tc: &mut Tc, f: Function, reads_iff: bool) -> Seen {
    fn opens(&mut self, tc: &mut Tc, d: DefId, k: usize) -> bool {
    fn take(&mut self, it: &Seen, entry: usize, back: bool, taken: Taken) {
    fn term(&mut self, tc: &mut Tc, read: &Read, (k, entry): (usize, &Entry)) -> Res {
    for (k, &entry) in items.iter().enumerate() {
    given: None,
    if it.kept.is_none() && out.equations.is_empty() {
    items: &[&Entry],
    kept: Option<&'k mut Vec<Unopened>>,
    kept: Option<&mut Vec<Unopened>>,
    laid: Laid,
    lemma: Lemma,
    lemmas: Vec<(Unopened, Laid)>,
    let (kind, code) = match it.why {
    let all = equations::opened(tc, it.lemmas, &out.givens, at_need);
    let code = "path-constructor-short-of-its-dimensions";
    let code = "simp-list-has-no-equation";
    let explicit = tc.row(head).telescope.iter().filter(|it| it.is_none());
    let mut it = Reading {
    let mut no = No::new(Kind::CannotInfer, Class::EntryUnusable, code, at)
    let mut no = No::new(Kind::RewriteNeedsPath, Class::CallIllFormed, code, at)
    let mut out = it.out;
    let mut written = items.iter().zip(roles).filter(|it| it.0.by.is_none());
    let named =
    let no = No::new(kind, Class::EntryUnusable, code, at).with("entry", listed[it.entry].part());
    let pair = written.clone().find(|it| it.1.a_where_pair).map(|it| {
    let passed;
    let Some(c) = tc.constructor(head) else {
    match it.why {
    names: Map<Item, Vec<(Head, bool, usize, Option<usize>)>>,
    no
    no.fields.extend(pair);
    no.says_little = Some(antt_tree::call::No::STANDS);
    Ok(out)
    out: Entries,
    proves: false,
    tc: &mut Tc,
    terms: Map<(Tm, bool), usize>,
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
    }
    }
    }
    }
    });
    };
    };
    };
) -> Res<Entries> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What each entry of a list is: an equation, a given, a fact, a definition to open, or several of these.
/// A lemma with its type looked at.
/// The refusal of `simp`'s list for this entry.
/// The refusal of a constructor with two dimensions or more, which states no single path.
/// The share for a second look at the type of an entry that names a `where` function.
const A_FACT_ALONE: Taken = Taken::Fact {
const TO_WRITE_A_TYPE: u64 = 10_000;
fn a_cube(tc: &mut Tc, head: &Head, at: Place) -> Res {
fn no_equation(tc: &mut Tc, items: &[&Entry], roles: &[Role], at: Place) -> Box<No> {
fn refused(it: NoEquation, listed: &[Listed], at: Place) -> Box<No> {
impl Reading<'_> {
impl Seen {
pub fn read(
struct Reading<'k> {
struct Seen {
use antt_tree::finding::Kind;
use antt_tree::{Item, Place};
use antt_values::data::any_node;
use antt_values::{DefId, Map, Node, Set, Tm, Val};
use crate::added::*;
use crate::iff::End;
use crate::lemma::Lemma;
use crate::list::{Entry, Function, Head, Is, Read};
use crate::no::{Class, No, Part, Res};
use crate::tc::Tc;
use crate::written::{How, Written};
use super::copies::Laid;
use super::{Entries, Given, Listed, NoEquation, Role, Taken, Unfit, Unopened, equations};
}
}
}
}
}
}
}
}
};
