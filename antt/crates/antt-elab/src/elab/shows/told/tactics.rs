// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What tactics have said: a refusal is made of its parts as the finding of its code, and a note by its sentence.

use super::{Teller, span, words};
use crate::ast::{GlobalId, Tm as A, TmRef};
use crate::elab::shows::error::{ElabError, Related};
use crate::elab::shows::forms::{self, cc, grind, grw, omega, rw};
use crate::elab::shows::kcx::*;
use crate::elab::shows::{Asker, Cx, Denied, Few, NotInScope, Printed};
use crate::hash::Set;
use crate::matter::clauses::{KernelsRefusal, Undetermined};
use crate::matter::{
    self, HeldMessage, Makes, NamedItem, NotYet, Outstanding, Part, Quoted, ShownTerm, of_code,
};
use crate::message::{Import, Part as Said, Parts};
use crate::report::{Note, NoteKind};
use crate::span::Span;
use crate::tactic::At;
use antt_terms::syntax::{DataId, DefId, RecordId, TmId};
use antt_text::show::items_shown;
use antt_tree::call::Remark;
use antt_tree::finding::Shown;
use antt_tree::made::OfACall;
use std::any::{Any, TypeId};

pub(super) mod grind_cc;
mod of_omega;
mod rewriting;
mod search;
mod sentences;
mod simp;
mod writable;

type Fields = [(String, Part)];

#[derive(Debug)]
pub(crate) struct Doing(pub [String; 2]);

impl crate::tactic::Doing for Doing {
    fn what(&self) -> String {
        self.0[0].clone()
    }
    fn about(&self) -> String {
        self.0[1].clone()
    }
}

fn definitions(all: Option<&Part>) -> Vec<DefId> {
    let def = |it: &Part| {
        if let Part::Ref(0, d) = it {
            Some(DefId(*d))
        } else {
            None
        }
    };
    if let Some(Part::List(all)) = all {
        all.iter().filter_map(def).collect()
    } else {
        Vec::new()
    }
}

fn field<'f>(fields: &'f Fields, name: &str) -> Option<&'f Part> {
    fields.iter().find(|it| it.0 == name).map(|it| &it.1)
}

struct Maker<'x, 't, 'a, 'g, 'v> {
    t: &'x mut Teller<'t, 'a, 'g, 'v>,
    /// where the call stands
    cx: Cx,
    call: TmRef,
    tactic: std::rc::Rc<str>,
    code: std::sync::Arc<dyn crate::tactic::Tactic>,
    at: Span,
    unnamed: Few<NotInScope>,
    printed: Few<Printed>,
    lacks: Vec<&'static str>,
    /// the places that a held refusal on something open names
    related: Vec<crate::elab::shows::error::Related>,
    /// the blank that the refusal is about
    open: Option<antt_terms::syntax::MetaId>,
    /// what was open when the call was made
    about: Option<crate::elab::shows::meta::Undetermined>,
}

impl<'x, 't, 'a, 'g, 'v> Maker<'x, 't, 'a, 'g, 'v> {
    fn of(t: &'x mut Teller<'t, 'a, 'g, 'v>, at: Span, fields: &Fields) -> Option<Self> {
        let (Part::Text(call), Part::Term(here, _)) =
            (field(fields, "@call")?, field(fields, "@here")?)
        else {
            return None;
        };
        let (arena, call) = t.back.nodes[call.ix()];
        t.el.in_arena(t.arena(arena));
        let A::Tactic { tactic, shape, .. } = t.el.ast.get(call) else {
            return None;
        };
        let (code, tactic, _) = t.el.tactic_of(*tactic, *shape);
        let cx = t.cx(Shown(*here));
        if let Some(Part::List(read)) = field(fields, "@read") {
            t.el.signature_state =
                (read[0] == Part::Flag(false)).then_some(crate::report::Signature::Admitted);
            t.el.of_an_abbrev = read[1] == Part::Flag(true);
        }
        if let Some(Part::List(all)) = field(fields, "@in-part") {
            let node = |it: &Part| {
                if let Part::Text(it) = it {
                    Some(t.back.nodes[it.ix()])
                } else {
                    None
                }
            };
            t.el.leave_fields_open.extend(all.iter().filter_map(node));
        }
        let (unnamed, printed, lacks, related, open, about) = Default::default();
        Some(Maker {
            t,
            cx,
            call,
            tactic,
            code,
            at,
            unnamed,
            printed,
            lacks,
            related,
            open,
            about,
        })
    }

    fn placed(&mut self, part: &Part) -> Option<(Cx, TmId)> {
        let (Part::Term(it, _) | Part::Written(it, _)) = part else {
            return None;
        };
        Some((self.t.cx(Shown(*it)), self.t.tm(Shown(*it))))
    }

    fn term(&mut self, part: &Part) -> Option<ShownTerm> {
        self.t.st.m.meter.probe();
        if let Part::Clipped(it, most) = part {
            let _begun = (*most <= 60).then(|| {
                self.t
                    .el
                    .printing_beginnings(crate::tactic::A_BEGINNING.max(10 * *most as usize))
            });
            return Some(self.term(it)?.clipped(*most));
        }
        let (shown, unnamed, print) = match part {
            Part::Form(how, it) if how == "@plain" => {
                return Some(self.term(&it.first()?.1)?.plain());
            }
            Part::Form(how, it) if how == "@computed" || how == "@written" => {
                let (cx, t) = self.placed(&it.first()?.1)?;
                let (shown, unnamed, print) = self.t.el.shown_tm(&cx, self.t.st, t);
                (
                    shown,
                    unnamed,
                    Some(Printed {
                        told_computed: how == "@computed",
                        ..print
                    }),
                )
            }
            Part::Form(how, it) => {
                let (cx, t) = self.placed(&it.first()?.1)?;
                let v = cx.k.eval(self.t.st, t);
                let v = if how == "@head" {
                    self.t.st.head_in_a_share(v)
                } else {
                    v
                };
                self.t.el.shown_val(&cx, self.t.st, &v, true)
            }
            Part::Term(it, _) => {
                let (cx, v) = (self.t.cx(Shown(*it)), self.t.val(Shown(*it)));
                let (shown, unnamed, _) = self.t.el.shown_val(&cx, self.t.st, &v, false);
                (shown, unnamed, None)
            }
            _ => {
                let (cx, t) = self.placed(part)?;
                let (shown, unnamed, print) = self.t.el.shown_tm(&cx, self.t.st, t);
                (shown, unnamed, Some(print))
            }
        };
        // nothing is said of names beneath a binder of the tactic's own
        let inner = if let Part::Form(_, it) = part {
            &it.first()?.1
        } else {
            part
        };
        if self.placed(inner)?.0.k.lvl() == self.cx.k.lvl() {
            self.unnamed.extend(unnamed);
        }
        print.into_iter().for_each(|it| self.printed.push(it));
        Some(ShownTerm::of(&shown))
    }

    fn whole(&self, table: u8, id: u32) -> Option<String> {
        let el = &*self.t.el;
        Some(match table {
            0 => el.def_read(DefId(id))?.name.to_string(),
            1 => el.data_read(DataId(id))?.sorts[0].name.to_string(),
            _ => el.record_read(RecordId(id))?.name.to_string(),
        })
    }

    fn as_written(&self, whole: &str) -> NamedItem {
        let el = &*self.t.el;
        match el.can_write(&self.cx, whole) {
            Some(written) => el.named_so(written, Some(whole)),
            None => el.named_as_said(whole),
        }
    }

    fn name(&mut self, part: &Part) -> Option<NamedItem> {
        let el = &*self.t.el;
        Some(match part {
            Part::Word(it) => el.named_bare(it, None),
            Part::Form(_, label) if let [(_, Part::Word(it))] = &label[..] => el.label_named(it),
            Part::Item(it) => el.named_by_its_row(GlobalId(it.0)),
            Part::Ref(table, id) => el.named_as_said(&self.whole(*table, *id)?),
            Part::Writable(table, id) => self.as_written(&self.whole(*table, *id)?),
            Part::Form(form, it)
                if let ("sort", Some(&Part::Ref(_, d)), Some(&Part::Number(_, at))) =
                    (&**form, field(it, "of"), field(it, "at")) =>
            {
                self.as_written(&el.data_read(DataId(d))?.sorts.get(at as usize)?.name)
            }
            _ => {
                let shown = self.term(part)?.part().print().into_text();
                self.t.el.named_as_shown(&shown)
            }
        })
    }

    fn quoted(&mut self, part: &Part, most: u32) -> Option<Quoted> {
        self.t.st.m.meter.probe();
        let text = match part {
            Part::Text(t) => self
                .t
                .el
                .as_a_call_writes(&self.cx, self.t.back.nodes[t.ix()].1),
            Part::Clipped(it, most) => return self.quoted(it, *most),
            Part::Word(it) => it.clone(),
            Part::Writable(..) => self.name(part)?.spelled().into(),
            Part::Form(form, _) if form == "sort" => self.name(part)?.spelled().into(),
            Part::Form(form, it)
                if let ("@field", Some(Part::List(path))) = (&**form, field(it, "path")) =>
            {
                let label = |it: &Part| match it {
                    Part::Word(it) if it.parse::<u32>().is_ok() => format!(".{it}"),
                    Part::Word(it) => format!(".{}", crate::names::written(it)),
                    _ => String::new(),
                };
                self.term(field(it, "of")?)?.part().in_a_note()
                    + &String::from_iter(path.iter().map(label))
            }
            _ => self.term(part)?.part().in_a_note(),
        };
        Some(
            self.t
                .el
                .quoted_as_kept(&crate::message::antt_syntax::clipped(&text, most as usize)),
        )
    }

    /// As a sentence writes it between backticks.
    fn said(&mut self, part: &Part) -> String {
        self.t.st.m.meter.probe();
        match part {
            Part::Number(below, n) => format!("{}{n}", if *below { "-" } else { "" }),
            Part::Wide(n) => n.to_string(),
            Part::Word(it) => it.clone(),
            Part::List(all) => {
                Vec::from_iter(all.iter().map(|it| format!("`{}`", self.said(it)))).join(", ")
            }
            Part::Item(_) | Part::Ref(..) | Part::Writable(..) => {
                self.name(part).map_or("…".into(), |it| it.spelled().into())
            }
            _ => (self
                .quoted(part, u32::MAX)
                .and_then(|it| it.text().map(String::from)))
            .unwrap_or("…".into()),
        }
    }

    fn note(&mut self, kind: NoteKind, text: String) {
        self.t.el.note_once(Note::new(self.at, kind, text));
    }

    fn refusal(&mut self, code: &str, at: Span, fields: &Fields) -> Option<ElabError> {
        self.t.st.m.meter.probe();
        if let ("derived-definitions-were-refused", Some(&Part::Ref(_, d))) =
            (code, field(fields, "sort"))
        {
            let sort = if let Some(&Part::Number(_, n)) = field(fields, "which") {
                n as u32
            } else {
                0
            };
            let (el, s) = (
                &*self.t.el,
                antt_terms::syntax::SortRef {
                    data: DataId(d),
                    sort,
                },
            );
            let name = el
                .seen
                .row_of_kernel(&[crate::elab::KernelRef::Sort(s)])?
                .name;
            let why = NotYet::of(Outstanding::WhyNothingIsDerived, el.underived(s).1.into());
            let finding = matter::depends_on_unadmitted::Finding::DerivedDefinitionsWereRefused {
                sort: el.named_bare(name, None),
                why,
            };
            return Some(el.finds_to_rest_on(at, name, || finding));
        }
        if let Some(it) = field(fields, "@is") {
            return self.held(it);
        }
        let read = (code == "omega-goal-is-not-read").then(|| of_omega::as_it_reads(self, fields));
        let fields = read.as_deref().unwrap_or(fields);
        macro_rules! of {
            ($($home:ty),+; $made:expr) => { None$(.or_else(|| Some($made(of_code::<$home>(<$home>::VARIANTS, code, fields, self)?))))+ };
        }
        if code == "omega-built-what-the-kernel-refuses" {
            let no = self.held(field(fields, "refusal")?)?.plain_words();
            return Some(ElabError::internal(
                at,
                format!(
                    "the kernel refuses a proof that `omega` has built ({no}). That is a bug in antt: please report it with the file, and prove this goal in another way"
                ),
            ));
        }
        let plugged = self
            .code
            .clone()
            .finding(code, fields, self, At(at))
            .map(|it| match (&it.kind, &it.limit) {
                (crate::elab::error::ElabErrorKind::ResourceLimit, None) => {
                    ElabError::internal(at, "a tactic's refusal does not say which limit was met")
                }
                _ => it,
            });
        let mut it = plugged
            .or_else(|| rewriting::refusal(self, code, at, fields))
            .or_else(|| {
                of!(forms::Finding, cc::Finding, grind::told::Finding, grw::Finding, omega::Finding, rw::Finding, forms::simp::Finding,
                    matter::any_tactic::Finding; |it| At(at).found(it))
            })
            .or_else(|| {
                of!(matter::rewrite_no_occurrence::Finding, matter::rewrite_needs_path::Finding, matter::cannot_infer::Finding;
                    |it| ElabError::of(at, it))
            })?;
        it.related.append(&mut self.related);
        if let Some(open) = self.open.take() {
            it = it.about(open);
        }
        let [expected, actual] =
            ["@expected", "@actual"].map(|side| Some(self.term(field(fields, side)?)?.part()));
        if expected.is_some() || actual.is_some() {
            it = it.with_sides(expected, actual);
        }
        if let Some(vain @ (Part::Term(v, _) | Part::Written(v, _))) = field(fields, "@vain")
            && let (v, Some((cx, t))) = (self.t.val(Shown(*v)), self.placed(vain))
        {
            let shown = self.t.el.shown_val(&cx, self.t.st, &v, false).0.print();
            self.t
                .el
                .look_later_for_what_it_is_stuck_on(&cx, self.t.st, at, &shown, (v, t));
        }
        for (_, more) in fields.iter().filter(|it| it.0 == "@more") {
            if let Some((code, fields)) = matter::form_of(more) {
                it = sentences::added(self, it, code, fields);
            }
        }
        search::besides(self, fields);
        field(fields, "@vain-at").inspect(|it| self.searched_in_vain(it));
        if let Some(Part::Ref(table, d)) = field(fields, "@abstract") {
            (it.related).extend(
                self.whole(*table, *d)
                    .map(|definition| Related::Abstract { definition }),
            );
        }
        if let all @ Some(_) = field(fields, "@unfold") {
            it = (self.t.el).asking_to_unfold(&self.cx, it, &definitions(all));
        }
        Some(self.guessing(it, fields))
    }

    /// Guesses what a line would open: the first of the goal's head form, the words, the call's terms and types, and what it has read.
    fn guessing(&mut self, mut it: ElabError, fields: &Fields) -> ElabError {
        let named @ Some(_) = field(fields, "@named") else {
            return it;
        };
        let goal = field(fields, "@goal").and_then(|it| self.placed(it));
        let head = goal.and_then(|(cx, t)| {
            self.t.st.within(1 << 14, |st| {
                let goal = cx.k.eval(st, t);
                let head = st.head_form(goal);
                crate::elab::shows::read_back_to_show_in(&cx.k, st, None, head, &[])
            })?
        });
        let (el, cx, mut had) = (&*self.t.el, &self.cx, Set::new());
        let shown = (it.message.found().iter()).filter_map(|it| match it {
            Said::Term(it) | Said::Clipped(it, _) => Some(items_shown(it)),
            _ => None,
        });
        let mut all = el.shut_in_terms(cx.k.theory(), head.as_slice(), |_| true);
        all.extend(shown.flatten().filter_map(|it| el.seen.definition_met(it)));
        all.extend(definitions(named));
        all.extend(definitions(field(fields, "@met")));
        // (the row first: to look at a body that is a hole would cost the refusal its record)
        let all = (all.into_iter()).filter(|&d| had.insert(d) && el.sealed_as(d).is_some());
        let all = all.filter(|&d| el.computes_under_a_line(cx, d) == Some(true));
        let all = all.filter(|&d| !el.seen.is_written_nowhere_here(d));
        let all = all.filter_map(|d| self.whole(0, d.0));
        let all = all.map(|definition| Related::Guessed { definition });
        it.related.extend(all.take(crate::elab::TRIED_AT_MOST));
        it
    }

    /// The term; if it shows nothing that is open, with the values of the lets that it names.
    fn through_lets(&mut self, part: &Part) -> Option<TmId> {
        let (cx, t) = self.placed(part)?;
        if self.t.el.holds_something_open(t) {
            return Some(t);
        }
        let v = cx.k.eval(self.t.st, t);
        Some(cx.k.quote(self.t.st, v))
    }

    fn held(&mut self, part: &Part) -> Option<ElabError> {
        match part {
            Part::No(code, at, fields) => self.refusal(code, span(*at), fields),
            Part::Open(t, what) => {
                let t = self.through_lets(t)?;
                let el = &*self.t.el;
                // (an instance is looked up once its type is known)
                use crate::elab::shows::meta::{
                    Origin,
                    Undetermined::{Level, Meta},
                };
                let waits = |it: &_| matches!(*it, Meta(m) if matches!(&el.metas.entry(m).origin, Origin::Implicit { binder, .. } if binder.instance));
                let first = el.metas.first_undetermined_in(el.terms(), t, true);
                // (a level of the entry's own text is given up with a call that a row goes past)
                let own = || {
                    let k = (self.t.made.told.level_blanks.iter())
                        .position(|it| self.at.covers(span(it.0)))?;
                    Some(Level(self.t.level_meta(k as u32)))
                };
                let open = first
                    .filter(|it| !waits(it))
                    .or(self.about)
                    .or(first)
                    .or_else(own)?;
                if let Meta(m) = open
                    && let its = self.t.as_it_waits(m)
                    && its != m
                {
                    self.t.el.metas.came_through.set(Some(its));
                }
                let refusal = self.t.el.not_fit_for_the_kernel(open, self.at, what);
                self.about = Some(open);
                Some(refusal)
            }
            _ => {
                let (cx, no) = self.denied(part)?;
                Some(self.t.el.kernel_error_in(&cx, self.t.st, no, self.at))
            }
        }
    }

    fn denied(&mut self, part: &Part) -> Option<(Cx, Denied)> {
        let Part::Kernel(t, ty) = part else {
            return None;
        };
        let ((cx, t), ty) = (self.placed(t)?, ty.map(|ty| self.t.val(Shown(ty))));
        let no = self.t.el.denied(self.t.st, &cx.k, t, ty);
        Some((cx, no))
    }

