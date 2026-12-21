











                    None
                    Some(p)
                ..it
                _ => quoted(tc.m, cx, f, Val::NONE)?,
                _ => Vec::new(),
                continue;
                far = far.max(1 + first.iter().position(|&it| it == x)?);
                if let Bound::For(p) = self.proofs.var(x).is {
                let ty = tc.m.quote(cx, it.ty);
                Part::Absent
                Part::Number(steps.into())
                Pf::Term(n) => self.bound_in(self.shown(n)),
                Pf::Tm(t) => tc.m.shift(t, far as u32),
                Pf::Val(v, _) => self.bound_in(v),
                plain: is_plain(tc, cx, it.term),
                tc.mk(antt_values::Node::The(ty, it.term))
                }
                } else {
            "entries",
            "plain",
            "steps",
            &plain,
            (cx, goal),
            (inner, x) = tc.m.assume(inner, dom);
            .all_free(t)
            .depth
            .into_iter()
            .map(|ix| cx.depth - 1 - ix);
            .max(tc.reach.iter().max().map_or(0, |it| it + 1))..cx.depth,
            4 * (tc.steps() - began) + 100_000,
            _ => return None,
            applied(tc, cx, (f, ty), &terms)
            call,
            doms.push(quoted(tc.m, inner, dom, Val::NONE)?);
            false => {
            for x in self.bound_in(v) {
            if !all.insert(p) {
            if steps > STEPS {
            in_brackets: Vec::new(),
            labels.push(label);
            let [f, ty] = [f, *ty].map(|v| tc.m.replaced(v, &put));
            let f = match s.proofs.row(*by).is {
            let named = match self.proofs.row(p).is {
            let stands = |x| {
            let terms = Vec::from_iter(terms.iter().map(|it| Some(tc.m.replaced((*it)?, &put))));
            levels: Vec::new(),
            name
            None => unwritten += 1,
            p = of;
            Part::List(entries.iter().map(|it| here(it.term)).collect()),
            Part::List(entries.iter().map(|it| Part::Flag(it.plain)).collect()),
            Pf::Tm(t) => self.tc.m.eval_in(self.call.cx.env, t),
            Pf::Val(v, _) => v,
            plain: plain(tc, t),
            return s.tc.note(s.tc.at, "grind-used-stopped", Vec::new());
            return;
            s.tc.m.name("h")
            self.uses.push((by, f, terms.to_vec()));
            Some(it) => entries.push(Entry {
            Some(it) if entries.iter().any(|had| had.term == it.term) => {}
            stated: false,
            tc,
            term,
            term: tc.m.shift(t, far as u32),
            todo.extend(named.into_iter().filter_map(stands));
            todo.extend(self.proofs.row(p).is.rows());
            true => it.term,
            ty,
            ty: it.ty,
            }
            }
            }
            } else {
            }),
            },
            };
            };
            };
        (
        (
        (
        ("came_to", Part::Word(with)),
        ("only", Part::Flag(tc.by_its_list_alone)),
        ("texts", Part::List(texts.into_iter().map(text).collect())),
        ("types", Part::List(entries.iter().map(stated).collect())),
        ("under", Part::Under(cx, goal, names.clone())),
        ("unwritten", Part::Number(unwritten)),
        ("without", Part::Word(without)),
        (cx, new) = s.tc.m.assume_so(cx, dom, false);
        ),
        ),
        ),
        ),
        _ => "at-a-limit",
        _ => return,
        all
        any_term: Default::default(),
        args.push((x, dom));
        chose_past_a_cut: Default::default(),
        cx,
        entries.extend(fact.map(|(t, ty)| Entry {
        false => "not-tried",
        false => Part::Absent,
        false => with,
        for &v in terms.iter().flatten().chain([&f]) {
        for_search: false,
        goal = s.tc.m.pi_cod(pi, new);
        goal,
        ground: true,
        if self.tc.stands.probe == Some(true) && terms.iter().any(Option::is_some) {
        if term.is_none() {
        kit: call.kit.clone(),
        let (dom, pi) = tc.term_pi(ty)?;
        let (mut all, mut todo) = (Set::default(), vec![proof]);
        let (old, name) = (s.proofs.var(x).val, s.proofs.var(x).name);
        let (term, ty) = tc.at_level_0(call.cx, (f.term, f.ty), &f.levels);
        let entry = written.and_then(|(f, _)| {
        let f = &it.function;
        let f = self.value_at_hand(f.0)?;
        let fact = it.filled.or((!it.is_a_lemma).then_some((term, ty)));
        let function = Function {
        let mut far = 0;
        let mut labels = Vec::new();
        let mut x = term.unwrap_or(Val::NONE);
        let new;
        let plain = |tc: &Tc, t| it.filled.is_none() || is_plain(tc, call.cx, t);
        let Some((dom, pi)) = s.tc.term_pi(goal) else {
        let term = match tc.m.infers(it.term) {
        let text = it.text.filter(|_| !it.bare);
        let whole = match self.proofs.row(p).is {
        list,
        Listed::a_term(Lemma::Term(term), function)
        match entry {
        names.push(if name == Name(0) {
        pieces: call.pieces.clone(),
        plain: Default::default(),
        plain: true,
        put.push((old, new));
        Rc::default()
        Some((f, far))
        Some((labels.iter().rev()).fold(whole, |v, &label| self.tc.m.proj(v, label)))
        Some(Err(None)) => "not-proved",
        Some(false) if !s.ground => {
        Some(Ok(())) => "proved",
        Some(true) if !s.ground => {}
        stated: !doms.is_empty(),
        steps,
        tc.cx
        tc.m.terms
        term = tc.m.out().lam(h, Binder::Term, term);
        term,
        texts.extend(text.map(|text| (text, tc.m.shift(term, far as u32))));
        true => came_to(
        true => came_to(tc, call, (cx, goal), &all, STEPS.min(tc.room() / 2)),
        true => Part::Under(cx, it.ty, names.clone()),
        ty = tc.m.pi_cod(pi, x);
        ty,
        vars.clone()
        while let Pf::Proj(of, label) = self.proofs.row(p).is {
        while let Some(p) = todo.pop() {
        whole = tc.m.out().pi(h, dom, whole);
        }
        }
        }
        }
        }
        }
        }
        } else {
        }));
        });
        });
        };
        };
        };
        };
    (cx, goal): (Cx, Val),
    );
    /// it begins with a λ for a premise
    /// The function as a value, and how many of the goal's first binders the instance needs; none if it names what a case has bound.
    /// The rows on which the proof rests.
    /// The value of a term at hand, or of a field of one.
    ];
    all: &[&Entry],
    call: &Call,
    fn rows_of(&mut self, proof: P) -> Set<P> {
    fn written_at(&mut self, (_, f, terms): &Use, first: &[V]) -> Option<(Val, usize)> {
    for &dom in doms.iter().rev() {
    for &x in &first[..far] {
    for ((_, (by, ty), terms), written) in used.iter().zip(written) {
    for it in &call.list {
    for term in &terms[..=last] {
    let (began, all) = (tc.steps(), Vec::from_iter(&entries));
    let (call, rows, tried) = (s.call, s.rows_of(proof), s.how.offers);
    let (f, h) = (tc.m.shift(f, doms.len() as u32), tc.m.name("h"));
    let (mut cx, mut goal, mut put, mut names) = (call.cx, call.goal, Vec::new(), Vec::new());
    let (mut inner, mut args, mut doms) = (cx, Vec::new(), Vec::new());
    let (mut term, mut whole) = (tc.app(f, &args), quoted(tc.m, inner, ty, Val::NONE)?);
    let (reach, notes) = (tc.reach.len(), tc.notes.len());
    let (tc, mut entries, mut texts) = (s.tc, Vec::<Entry>::new(), Vec::new());
    let args = args.collect::<Option<Vec<_>>>()?;
    let args = args.into_iter().map(|(x, dom)| quoted(tc.m, inner, x, dom));
    let call = Call {
    let done = tc.for_words(|tc| tc.a_later_step(2 * steps, |tc| courses::on_trial(tc, &call)));
    let far = written.iter().flatten().map(|it| it.1).max().unwrap_or(0);
    let fields = vec![
    let first = if let Pf::Lam(_, vars, _) = &s.proofs.row(proof).is {
    let here = |t| Part::TmUnder(cx, t, names.clone());
    let last = terms.iter().rposition(Option::is_some)?;
    let list = all.iter().map(listed).collect();
    let listed = |it: &&Entry| {
    let mut levels =
    let mut unwritten = 0;
    let mut used = std::mem::take(&mut s.uses);
    let names = Rc::<[Name]>::from(names);
    let plain = Vec::from_iter(entries.iter().filter(|it| it.plain));
    let probe = s.tc.stands.probe;
    let stated = |it: &Entry| match it.stated {
    let steps = tc.more(STEPS);
    let text = |(text, t)| Part::Row(vec![("text", Part::Text(text)), ("term", here(t))]);
    let ty = tc.m.eval_in(cx.env, whole);
    let with = match tried {
    let without = match with == "proved" && plain.len() < all.len() {
    let written = Vec::from_iter(used.iter().map(|it| s.written_at(it, &first)));
    levels.all(|l| l >= tc.cx.depth || tc.written.contains(&l))
    match done {
    match probe.map(|it| it && s.can_be_shown(s.call.cx, s.call.goal)) {
    plain: bool,
    pub fn notes_a_use(&mut self, by: P, f: (P, Val), terms: &[Option<Val>]) {
    pub fn value_at_hand(&mut self, mut p: P) -> Option<Val> {
    Some(Entry {
    stated: bool,
    steps: u64,
    tc.note(tc.at, "grind-used", fields);
    tc.notes.truncate(notes);
    tc.reach.extend(
    tc.reach.truncate(reach);
    tc: &mut Tc,
    term: Tm,
    ty: Val,
    used.retain(|it| rows.contains(&it.0));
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
    } else {
    })
    };
    };
    };
    };
    };
    };
) -> &'static str {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The note of a probe of `grind`: a call of `grind_qf` on the instances that the proof has used, and whether it proves the goal.
/// An instance: its proof, the function with its type, and a term for each argument that is no premise.
/// It names no variable of the call's context that the text cannot write.
/// Makes the note, once the proof has been checked.
/// The function applied up to its last term, under a λ for each premise before that.
/// What `grind_qf` makes of the goal from these entries.
fn applied(tc: &mut Tc, cx: Cx, (f, mut ty): (Tm, Val), terms: &[Option<Val>]) -> Option<Entry> {
fn came_to(
fn is_plain(tc: &Tc, cx: Cx, t: Tm) -> bool {
impl Search<'_, '_, '_> {
pub fn offer(mut s: Search, proof: P) {
pub type Use = (P, (P, Val), Vec<Option<Val>>);
struct Entry {
use antt_values::{Binder, Cx, Name, Set, Tm, Val};
use crate::lemma::Lemma;
use crate::list::Function;
use crate::no::Part;
use crate::Tc;
use std::rc::Rc;
use super::list::Listed;
use super::proof::{Bound, P, Pf, V};
use super::read::quoted;
use super::{Call, STEPS, Search, courses};
}
}
}
}
}
}
