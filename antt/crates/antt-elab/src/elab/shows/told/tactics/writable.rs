




























                        (self.on).show_tm_with_texts(st, (variable, here), None, [].into());
                        .filter(|it| scope.writable(l) && it.shadows.is_empty())
                        .is_some_and(|(written, printed)| **written == *printed.print())
                        .map(|c| &*c.name),
                        .map(|it| it.hint)
                        .map(|s| &*s.name),
                        j += 1;
                        None => checked.then_some(Tells::All),
                        Some(&later) if explicit[j] => self.tells_of_its_type(ts, st, later, under),
                        Some(_) => None,
                    (self.names[level].as_ref().zip(printed))
                    .any(|j| ts.field(all, j).0 == label && self.on.field_hidden(r, j as u32))
                    blanks.push(ts.add(K::I0));
                    blanks[blanks.len() - 1]
                    decl.and_then(|d| d.cons.get(c.con as usize))
                    decl.and_then(|d| d.sorts.get(s.sort as usize))
                    let (mut j, index) = (k + 1, |j: usize| (j - k - 1) as u32);
                    let printed =
                    let tells = match arguments.get(j) {
                    let variable = ts.add(K::Var(Ix((depth - 1 - level) as u32)));
                    let x = arguments.pop().expect("there is one");
                    self.mentioned[level] = true;
                    self.names[level].is_some()
                    Some(scope.facts(l))
                    subst0(ts, s, body, x)
                    tells.is_some_and(|tells| stands_bare(ts, types[j], tells, index(j)))
                    while j < arguments.len() && !antt_text::print::occurs(ts, types[j], index(j)) {
                    || self.on.a_path_leads_to(t)
                    }
                    };
                !(0..all.len()).any(|j| self.may_be_private(ts, st, ts.field(all, j).0))
                && (declared.as_ref()).is_some_and(|(types, explicit)| {
                (0..all.len())
                (0..self.cx.k.lvl().0 as usize).map(written).collect()
                (Declared::Con(c), ty, data.nparams())
                )
                )
                .all(|(part, more)| self.holds(ts, st, part, under + more));
                .all(|level| {
                .collect(),
                .filter(|&level| self.mentioned[level])
                .is_some_and(|level| {
                .iter()
                .map(|it| it.as_ref().map(|_| ()))
                .row_of_kernel(&want)?
                .seen
                .telescope
                _ => break,
                false => self.with_blanks(ts, st, arguments[k], (under, false), blanks),
                K::Lam(_, body) if !arguments.is_empty() => {
                K::The(_, u) => u,
                let data = self.on.data_read(c.data)?;
                let decl = self.on.data_read(c.data);
                let decl = self.on.data_read(s.data);
                let ty = data.cons.get(c.con as usize)?.ctor_ty;
                let written = |l| {
                name.is_some_and(|name| self.on.can_write(name).is_some())
                return false;
                return None;
                return Some(ts.add(K::Var(Ix(x.0 - n))));
                Some(
                Some(
                term
                texts.push((ts.add(K::I0), text.clone()));
                texts[texts.len() - 1].0
                true => {
                }
                }
                })
                }),
                });
                };
            "a signature (or in a `data` or `record` declaration, which is all signature)",
            "give the `abbrev` another value",
            "make this another type",
            "the body of an `abbrev`, with which others compute wherever it unfolds",
            "write a term in place of the call of `search` (antt does not know that the one shown can be written here: it may name what cannot be named at this place, be in the kernel's own syntax, or hold an entry of the list under a binder that `search` made, where a tactic in the entry may find something else)"
            "write a term in place of the call of `search` (the one that is shown is cut short)"
            "write that term in place of the call of `search` (`_` is an argument that cannot be written here, and that antt finds by itself)"
            && (0..depth)
            && (ts.children_under(t).into_iter())
            (None, K::App(..) | K::Lam(..) | K::Pi(..)) => true,
            (None, K::ExtBody(_, ends)) => ts.as_path_boundary(ends).is_some(),
            (None, K::ILam(..) | K::ExtLam(..) | K::ExtApp(_) | K::Ext(..) | K::CofEq(..)) => true,
            (None, K::Lit(_) | K::Type(_) | K::I0 | K::I1) => true,
            (None, K::Proj(_, f)) => !self.may_be_private(ts, st, f),
            (None, K::Rec(all)) => {
            (None, K::RecTy(_) | K::Let(..) | K::Elim(..)) => true,
            (None, K::Sys(_)) => ts.as_path_boundary(t).is_some(),
            (None, K::Var(Ix(i))) => (self.names.len().checked_sub(1 + (i - under) as usize))
            (None, K::Var(Ix(i))) if i < under => true,
            (shown.expect("no text is listed"), found, [].into())
            (Some(name), _) => {
            .any(|word| word == BLANK);
            .by_live_names(st, self.el, &[], self.cx.k.lvl().0, |scope, _| {
            .collect();
            .map(|(name, level)| name.filter(|_| reach.contains(&level)))
            _ => (arguments.into_iter()).fold(head, |f, x| ts.add(K::App(f, x))),
            _ => false,
            _ => false,
            _ => None,
            _ => return None,
            _ => return None,
            _ => spine_of(ts, t),
            _ => {}
            all.is_some_and(|all| {
            arguments.into_iter().skip(parameters).collect()
            arguments.push(x);
            arguments[k] = match told {
            Declared::Con(c) => [KernelRef::Con(c); 2],
            Declared::Def(d) => [KernelRef::Def(d), KernelRef::Sealed(d)],
            head = f;
            head = f;
            head = match ts.get(head) {
            K::Con(_, fields) => (t, ts.arg_vec(fields)),
            K::Con(_, fields) => parts.extend(ts.arg_vec(fields)),
            K::Con(c, _) => ts.add(K::Con(c, ts.args(&arguments))),
            K::Con(c, _) => {
            K::Con(c, _) if head == t => Tells::After(self.on.data_read(c.data)?.nparams()),
            K::Con(c, _) | K::PathCon(c, _) => {
            K::DataTy(..) | K::RecordTy(..) => parts.extend(arguments),
            K::DataTy(s, _) => {
            K::Def(d, _) => (Declared::Def(d), self.on.def_read(d)?.ty, 0),
            K::Def(d, _) => Some(self.on.def_read(d).map(|d| &**d.name)),
            K::Lam(..) => !arguments.is_empty(),
            K::RecordTy(r, _) => Some(self.on.record_read(r).map(|r| &*r.name)),
            K::The(..) => true,
            K::Var(_) | K::Def(..) => Tells::All,
            K::Var(Ix(i)) if i == index && head == part => return true,
            known: Map::default(),
            let all = self.on.record_read(r).map(|it| it.fields);
            let body = self.with_blanks(ts, st, body, (under + 1, checked), blanks);
            let free = x.0.checked_sub(under)?;
            let ItemRef::Record(r) = read.item() else {
            let K::Pi(_, a, b) = ts.get(rest) else {
            let shown = on.show_tm_with_texts(st, (found, &here), None, [].into());
            let Some((term, text)) = (free < n).then(|| &listed[(n - 1 - free) as usize]) else {
            let term = crate::elab::termmap::shifted(ts, *term, 0, under);
            let told = !self.holds(ts, st, arguments[k], under)
            mentioned: vec![false; names.len()],
            names,
            on,
            reads,
            rest = a;
            rest = b;
            return known;
            return None;
            return t;
            return ts.add(K::Lam(x, body));
            return under == 0 || &**text == BLANK;
            self.el
            Some(if writable.holds(ts, st, term, under) {
            texts,
            types.push(a);
            }
            }
            }
            }
            }
            } else {
            })
            })
            })
            };
            };
            };
            };
            };
        "`search` stands in {place}, so the proof that it found is part of what others read: `{shown}`. There is no `Prop`, and another proof would {would}. To choose the proof yourself, {choose}. `search` tries a listed term, then `refl`, then, of hypotheses that fit alike, the one that is bound last in the text, which need not be the last that a goal lists. Where all that finds nothing, it tries the fields of a hypothesis that is a record{at_the_end}"
        && !whole.contains('‹')
        && (!untold || !all_shown || typed && holds(usize::MAX));
        && (shown.split(|c: char| c.is_whitespace() || "(){}⦃⦄".contains(c)))
        &mut self,
        &mut self,
        &self,
        (_, false) => {
        (false, true) => {
        (st, reads): (&mut Reader<'_, '_>, usize),
        (st.reads_noted().reads.iter().take(self.reads)).any(|read| {
        (t, here): (TmId, &WrittenHere),
        (Tells::After(parameters), (head, arguments)) if matches!(ts.get(head), K::DataTy(..)) => {
        (Tells::All, _) => vec![ty],
        (true, true) => "write that term in place of the call of `search`",
        (true, true) if shows_a_blank => {
        (under, checked): (u32, bool),
        (with_heads_applied(ts, s, shown), texts.into())
        )
        ),
        ),
        _ => return false,
        a_field && st.within(50_000, |st| on.cx.k.check(st, found, *of).is_ok()) == Some(true);
        a_field |= matches!(node, K::Proj(..) | K::Rec(_) | K::Meta(_))
        all
        arguments.push(x);
        blanks: &mut Vec<TmId>,
        crate::report::is_quoted_whole(&whole) && !whole.ends_with(antt_text::print::CUT_MARKER);
        end -= 1;
        false => (
        for k in (0..arguments.len()).rev() {
        head = f;
        if !applies {
        if let K::Lam(x, body) = ts.get(t) {
        if let K::SubTy(a, _, _) = ts.get(rest) {
        if let Some(&known) = self.known.get(&(t, under)) {
        if let Some((_, text)) = self.texts.iter().find(|(at, _)| *at == t) {
        if self.holds(ts, st, t, under) {
        let (head, arguments) = spine_of(ts, part);
        let (head, mut arguments) = match ts.get(t) {
        let (mut head, mut arguments) = (node, Vec::new());
        let (mut writable, mut texts) = (Writable::at(on, (&mut *st, reads), &[]), Vec::new());
        let (of, mut rest, parameters) = match ts.get(head) {
        let all = here
        let applied = (arguments.into_iter().rev()).fold(head, |f, x| ts.add(K::App(f, x)));
        let applies = match ts.get(head) {
        let declared = self.declared(ts, head, arguments.len());
        let depth = self.names.len();
        let explicit = (0..arguments).map(|k| matches!(names.get(k), Some(None)));
        let here = match (whole_name, ts.get(t)) {
        let mut head = t;
        let mut types = Vec::with_capacity(parameters + arguments + 1);
        let n = listed.len() as u32;
        let names = self.on.argument_names(of)?;
        let names: Vec<_> = (on.written_names(st).into_iter().zip(0..))
        let reach = &on.reach;
        let shown = map_vars(ts, s, over, 0, &mut |_, under, x| {
        let tells = match ts.get(head) {
        let want = match of {
        let whole_name: Option<Option<&str>> = match ts.get(t) {
        loop {
        match ts.get(head) {
        match ts.get(head) {
        matches!(&whole, crate::message::Part::Term(it) if it.has_a_field_of_no_known_record());
        mut self,
        None => ("", s.len()),
        None => {
        of: Option<&Val>,
        on: &'o On<'o, 'a>,
        return (t, texts);
        return s;
        self.cx
        self.el.can_write(self.cx, name).map(|_| ())
        self.el.data_read(d)
        self.el.def_read(d)
        self.el.field_is_hidden(r, field as usize)
        self.el.record_read(r)
        self.el.seen.a_path_leads_to(self.el.terms().get(item))
        self.el.show_tm_with_texts(self.cx, st, t, of, texts)
        self.holds(ts, st, t, 0)
        self.holds(ts, st, t, under).then_some(tells)
        self.known.insert((t, under), all);
        Some(
        Some((types.split_off(parameters), explicit.collect()))
        Some(begun) => ("over ", begun.len()),
        Some(shown) => (shown, as_written, texts),
        Some(with_heads_applied(ts, s, applied))
        st.probe_stack();
        st.probe_stack();
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &Reader<'_, '_>,
        st: &Reader<'_, '_>,
        t: (TmId, &WrittenHere),
        t: TmId,
        t: TmId,
        texts: &'o [(TmId, std::sync::Arc<str>)],
        texts: antt_text::copy::Texts,
        true => (
        ts: &Terms,
        ts: &Terms,
        ts: &Terms,
        types.push(rest);
        under: u32,
        while let K::App(f, _) | K::Proj(f, _) = ts.get(head) {
        while let K::App(f, x) = ts.get(head) {
        while types.len() < parameters + arguments {
        Writable {
        Writable::at(on, (&mut *st, reads), &texts).holds_as_shown(ts, st, (as_written, &here))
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
        }
        })
        });
        };
        };
        };
        };
        };
        };
        };
    (found, of): (TmId, &Val),
    (head, arguments)
    (over, listed): (TmId, &[(TmId, Arc<str>)]),
    (shown, texts.iter().cloned().chain(blanks).collect())
    (signature, at_the_end): (bool, &str),
    (st, reads): (&mut Reader<'_, '_>, usize),
    )
    ) -> bool {
    ) -> Option<crate::message::Part> {
    ) -> Option<Tells> {
    ) -> Self {
    ) -> TmId {
    // (a print that was stopped does not hold the whole term)
    // (the kernel types a proof that may hold a field, which reads all its records)
    After(usize),
    All,
    arguments.reverse();
    Con(ConRef),
    const MAX: usize = 4_000;
    Def(DefId),
    false
    fn a_path_leads_to(&self, item: TmId) -> bool {
    fn argument_names(&self, of: Declared) -> Option<Vec<Option<()>>> {
    fn at(
    fn can_write(&self, name: &str) -> Option<()> {
    fn data_read(&self, d: DataId) -> Option<&'a antt_terms::data::DataDecl> {
    fn declared(&self, ts: &Terms, head: TmId, arguments: usize) -> Option<(Vec<TmId>, Vec<bool>)> {
    fn def_read(&self, d: DefId) -> Option<crate::elab::shows::seen::DefIface<'a>> {
    fn field_hidden(&self, r: RecordId, field: u32) -> bool {
    fn holds(&mut self, ts: &Terms, st: &Reader<'_, '_>, t: TmId, under: u32) -> bool {
    fn holds_as_shown(
    fn may_be_private(&self, ts: &Terms, st: &Reader<'_, '_>, label: Name) -> bool {
    fn record_read(&self, r: RecordId) -> Option<&'a antt_terms::record::RecordDecl> {
    fn show_tm_with_texts(
    fn tells_of_its_type(
    fn with_blanks(
    fn written_names(&self, st: &mut Reader<'_, '_>) -> Vec<Option<Arc<str>>> {
    format!(
    format!("{}… [{over}{more} more characters]", &s[..end])
    if blanks.is_empty() || !writable.holds(ts, st, shown, 0) {
    if s.len() <= MAX {
    known: Map<(TmId, u32), bool>,
    let (as_written, texts) = as_written.unwrap_or((found, [].into()));
    let (as_written, texts) = with_blanks(on, ts, (&mut *st, reads), as_written, texts);
    let (mut head, mut arguments) = (t, Vec::new());
    let (mut writable, mut blanks) = (Writable::at(on, (&mut *st, reads), &texts), Vec::new());
    let (over, all) = match s.strip_suffix(antt_text::print::CUT_MARKER) {
    let (place, would) = match signature {
    let (ts, reads) = (on.el.terms(), st.reads().reads.len());
    let (whole, as_written, texts) = match shown {
    let all_shown =
    let as_written = visiting_at_most(on.el.seen.stack(), crate::elab::shows::SHOWN_STEPS, |s| {
    let blanks = blanks.into_iter().map(|at| (at, BLANK.into()));
    let choose = match (offered, all_shown) {
    let here = on.el.what_the_text_writes(on.cx, st, found);
    let more = all.saturating_sub(end);
    let mut a_field = false;
    let mut end = MAX;
    let mut holds = |reads| {
    let mut parts = match (tells, spine_of(ts, ty)) {
    let offered = holds(reads)
    let shown = clip(whole.clone());
    let shown = on.show_tm_with_texts(st, (as_written, &here), Some(of), texts.clone());
    let shown = writable.with_blanks(ts, st, t, (0, true), &mut blanks);
    let shows_a_blank = texts.iter().any(|(_, text)| &**text == BLANK)
    let typed =
    let untold =
    let whole = whole.print().into_text();
    map_nodes(ts, s, t, 0, false, &mut |s, _, node| {
    mentioned: Vec<bool>,
    names: Vec<Option<std::sync::Arc<str>>>,
    on: &'o On<'o, 'a>,
    on: &On<'_, '_>,
    on: &On<'_, '_>,
    pub cx: &'o Cx,
    pub el: &'o Elab<'a>,
    pub reach: Vec<u32>,
    reads: usize,
    s.probe();
    st.reads();
    st: &mut Reader<'_, '_>,
    t: TmId,
    texts: &'o [(TmId, std::sync::Arc<str>)],
    texts: antt_text::copy::Texts,
    ts.for_each_reachable(&[found], |_, node| {
    ts: &Terms,
    use crate::elab::shows::termmap::{Steps, map_nodes, subst0};
    while !s.is_char_boundary(end) {
    while let K::App(f, x) = ts.get(head) {
    while let Some(part) = parts.pop() {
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
    }
    }
    }
    })
    });
    });
    };
    };
    };
    };
    };
    };
#[derive(Clone, Copy)]
) -> (TmId, antt_text::copy::Texts) {
) -> String {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The note that shows the proof which `search` has found, and whether its reader can write it.
/// `over`: the proof `found` over a variable for each of the `listed` terms, which is shown by its text where it cannot be written as it reads back.
/// Where the call stands, with the levels of the variables that its author can write.
const BLANK: &str = "_";
enum Declared {
enum Tells {
fn clip(s: String) -> String {
fn spine_of(ts: &Terms, t: TmId) -> (TmId, Vec<TmId>) {
fn stands_bare(ts: &Terms, ty: TmId, tells: Tells, index: u32) -> bool {
fn with_blanks(
fn with_heads_applied(ts: &Terms, s: &mut Bounded, t: TmId) -> TmId {
impl Writable<'_, '_> {
impl<'a> On<'_, 'a> {
impl<'o, 'a> Writable<'o, 'a> {
pub(super) fn note(
pub(super) struct On<'o, 'a> {
struct Writable<'o, 'a> {
use antt_terms::globals::ItemRef;
use antt_terms::syntax::{ConRef, DataId, DefId, Ix, Name, RecordId, Terms, Tm as K, TmId};
use crate::elab::shows::kcx::*;
use crate::elab::shows::termmap::{Bounded, map_vars, visiting_at_most};
use crate::elab::shows::{Cx, Elab, KernelRef, WrittenHere};
use crate::hash::Map;
use std::sync::Arc;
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
