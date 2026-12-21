

























                                return None;
                                return None;
                                return None;
                            // (an instance field that a case passes over gets its name from a pass that isn't run here)
                            if fields.iter().flatten().any(|it| it.instance) {
                            lent.clone_from(its);
                            let fields = &self.seen.row(its[0]).telescope;
                            let PatHead::Con(lent) = &mut case.con else {
                            let Some(Head::Con(its)) = &heads[lent[0].0 as usize] else {
                            None => (*id == path).then_some(&paths),
                            of.0 + begins == it.at.start as usize && *of.1.name == *it.name
                            Some(k) => Some(heads[k].as_ref()?),
                            Some(k) if variable(&words[k]).is_some() => None,
                            whole_paths.push(TmRef(at));
                            }
                            };
                            };
                        *tm = Tm::Head(head.cloned().unwrap_or(Head::Local(*id)));
                        *tm = Tm::Head(heads[lent[0].0 as usize].clone()?);
                        false => Reading::Wants(wanted),
                        for case in cases {
                        found.retain(|it| !it.0);
                        if let Word::Item(_) = words[lent[0].0 as usize] {
                        let alike = it.found.is_some() && it.found == of.1.calls.map(|d| d.0);
                        let head = match ids.iter().position(|it| it == id) {
                        let here = |of: &&(usize, &LeftOut)| {
                        let of = left_out.iter().find(here)?;
                        Some((alike, (of, it.within, it.open)))
                        sort: GlobalId(k as u32),
                        true => Reading::Otherwise,
                        }
                        }
                        };
                        };
                    .filter_map(|b| Some(toks.binder_id(b.name?))),
                    // (first the calls whose instance has another head than the one that was found)
                    // (the reading ended early, and this one may decide the others)
                    _ => {}
                    if found.iter().any(|it| !it.0) {
                    kind: GlobalKind::Con {
                    let known = |it: antt_refiner::LeftOut| {
                    let lent = Import::lent_as(Trial::word(k), GlobalId(k as u32), None);
                    let mut found = Vec::from_iter(found.into_iter().filter_map(known));
                    let mut wanted = one_for_each(found.into_iter().map(|it| it.1));
                    match wanted.is_empty() {
                    name: Trial::word(k),
                    return None;
                    scoper.guest_global(&lent, whole).ok()?;
                    self.may_read(t).then_some(())?;
                    site: crate::scope::Site { file, span: whole },
                    Some(toks.binder_id(*name))
                    super::derived::free_levels(ts, t, l, &mut |named| todo.push(named));
                    Tm::Elim { cases, .. } => {
                    Tm::Head(Head::Con(lent)) => {
                    Tm::Head(Head::Local(id)) => {
                    wanted.truncate(if refused { 1 } else { usize::MAX });
                    }
                    }
                    }
                    }
                    }
                    },
                    };
                && self.around.kinds[l as usize] == LevelKind::Term
                (&self.level_names, &self.place.level_bounds),
                (&Vec::from_iter((0..depth).map(id_of)), params),
                (body, bound) = (*under, bound + these.len());
                (l, *kind as u8, number(ty), number(value)).hash(&mut asked);
                (these.iter().filter(|b| b.kind == BinderKind::Instance))
                .with_lines(lines);
                _ => (" ", ""),
                _ => None,
                _ => Trial::word(k),
                crate::build::Builder::alone(antt_terms::StackBudget::UNLIMITED).group(&[], &[]);
                crate::token::Guests::none_on(stack),
                entries: Vec::from_iter(entries.iter().map(|it| (next(), it.1.map(|_| next())))),
                faces: Vec::from_iter(faces.iter().map(|it| (next(), it.1))),
                for t in std::iter::once(ty?).chain(value) {
                Head::Con(vec![self.seen.row_of(it)?])
                if let Some(Head::Con(_)) = head {
                k.map_or(BinderId::NONE, |k| ids[k])
                LamBinder::Implicit { field, name } if field.instance => {
                let (ty, value) = around.entries[l];
                let k = words.iter().position(|it| *it == Word::Variable(l));
                let Tm::Lam(these, under) = ast.get(body) else {
                match tm {
                matched: self.around.ambient.matched.clone(),
                params,
                printed: next(),
                Reread::Open(found, refused) => {
                Reread::Read(false) => Reading::Otherwise,
                Reread::Read(true) => Reading::Back,
                Reread::Untold => return None,
                return Reread::Untold;
                rows.push(crate::scope::GlobalEntry {
                self.seen.limit_felt(it);
                self.seen.stack(),
                Some(Head::Con(_)) => "_".to_string(),
                Some(LevelKind::Cof) => (" (", " : 𝔽)"),
                Some(LevelKind::Dim) => (" (", " : 𝕀)"),
                Span::new(0, src.len()),
                symbols: symbols.map(|it| it.0).collect(),
                text,
                too_deep(no.kind == crate::error::SyntaxErrorKind::ResourceLimit);
                too_deep(no.kind == crate::scope::ScopeErrorKind::ResourceLimit);
                }
                }
                }
                }
                }
                });
                };
            (_, (ty, value)) => Some((ty?, value)),
            (LevelKind::Cof, _) => Some((ts.add(K::CofType), None)),
            (LevelKind::Dim, _) => Some((ts.add(K::IType), None)),
            (LevelKind::Prf, (ty, _)) => Some((ty?, None)),
            (self.number(clause), at).hash(&mut asked);
            (whole_paths.into_iter()).for_each(|it| ast.meant_from_outside(it));
            ),
            );
            );
            .around
            .assumed
            .filter(|it| it.1 <= depth)
            .filter(|l| **l < depth);
            .filter_map(|(name, k)| Some((crate::names::Name::of_canonical(name).ok()?, k)));
            .flat_map(|it| &it.0)
            .flat_map(|it| std::iter::once(it.0).chain(it.1));
            .iter()
            .iter()
            .iter()
            .peekable();
            // (twice, so that only the expected type tells which is meant)
            _ => fit &= self.seen.holds_what_it_names(form),
            _ => None,
            _ => {}
            _ if !named[l] => Some((ts.add(K::RecTy(none)), Some(ts.add(K::Rec(none))))),
            antt_refiner::reread(m, &tree, &host, &there)
            are_all,
            around,
            candidates,
            clippy::disallowed_methods,
            drop(scoper);
            fit
            for (k, head) in heads.iter().enumerate() {
            for (tm, at) in ast.terms_mut().zip(0..) {
            for k in 0..words.len() {
            ids.push(BinderId::at(Span::new(from, from + name.len())));
            if !std::mem::replace(&mut met[l as usize], true)
            if *kind != LevelKind::Term || named.as_ref().is_none_or(|it| it[l]) {
            if it != Limit::Steps || self.seen.max_steps() < STEPS {
            instances,
            K::Meta(_) => fit = false,
            left: READINGS.into(),
            let (before, after) = match kind {
            let (mut body, mut bound) = (root, 0);
            let (mut group, node) = scoper.guest_term(e, group);
            let (mut rows, file) = (GlobalTable::default(), crate::scope::FileId(u32::MAX));
            let (stream, lines) = names.tokens_and_lines();
            let (tree, e) = parsed.inspect_err(unparsed).ok()?;
            let (ty, value) = self.around.entries[l as usize];
            let (whole, guests) = (
            let ast = group.raw_ast();
            let binders = instances.map(|l| id_of(*l)).collect();
            let definitions = candidates.map_or(&[][..], |it| &it.1);
            let from = src.len();
            let group =
            let id_of = |l: u32| {
            let kind = variable(word).map(|l| self.around.kinds[l as usize]);
            let mut all = crate::values::taken(globals, m, &all).into_iter();
            let mut names = crate::names::NameTable::new(&src, brand);
            let mut next = || all.next().expect("as many");
            let mut scoper = crate::scope::Scoper::new(&src, stream, &tree, file, &mut rows, stack)
            let mut whole_paths = Vec::new();
            let name = match heads[k] {
            let Ok(tree) = tree.inspect_err(|_| felt(Limit::Stack)) else {
            let parsed = crate::parse::parse_term(&src, &toks, stream.end(), stack);
            let root = group.raw_ref(&node.inspect_err(unscoped).ok()?);
            let symbols = self.place.symbols.iter().filter(|_| unfolds);
            let text = (crate::scope::Toks::new(&src, stream), &*ast, body);
            let there = antt_refiner::There {
            let toks = crate::layout::layout_term(&src, toks).ok()?;
            let toks = crate::token::lex_stretch(&src, whole, &[], lines, guests).ok()?;
            let too_deep = |it: bool| it.then(|| self.seen.limit_felt(Limit::Stack));
            let tree = crate::trees::lower::lower_a_type(
            let unparsed = |no: &crate::error::SyntaxError| {
            let unscoped = |no: &crate::scope::ScopeError| {
            level_names,
            match read.inspect_err(|met| felt(Limit::of(met.resource))).ok()? {
            matched,
            named.extend(0..self.place.blocks.params().min(depth));
            None => None,
            Ok(ts.add(K::Var(antt_terms::syntax::Ix(u32::MAX - (depth - i)))))
            parameters: Default::default(),
            place,
            public,
            reason = "the core's looks list what they read"
            return Reading::Untried;
            return Reading::Untried;
            scoper.lent_levels = &levels;
            seen,
            self.elaborated(text, (&id_of, &named), (t, depth), (&left_out, begins))
            settled: Default::default(),
            shared,
            Some(ambient) => Some(ambient.candidates.as_ref()?),
            spent: Default::default(),
            src.push_str(&name);
            src.push_str(after);
            src.push_str(before);
            stream.grow(toks);
            Tm::Lam(these, _) => binders.extend(these.iter().filter_map(|b| match b {
            Tm::Pi(these, _) => binders.extend(
            told.extend(open);
            trees: RefCell::new(Walk::over(seen.terms(), &ByNumber, &unrenamed)),
            ts.for_each_reachable(&[t], |_, form| look(form));
            wanted.push(site);
            while bound <= ids.len() {
            with_instances(ast, stream, binders, definitions, &self.around.ambient);
            Word::AtTheBlocks(it) => Head::global(self.seen.row_of(it)?),
            Word::Item(it @ Referent::Con(_)) | Word::AtTheBlocks(it @ Referent::Con(_)) => {
            Word::Item(it) => Head::FromOutside(self.seen.row_of(it)?),
            Word::Shared(it) => Head::Con(vec![self.seen.row_of(it)?; 2]),
            Word::Variable(_) => return None,
            Word::Variable(l) => Some(*l),
            {
            }
            }
            }
            }
            }
            }
            }
            }
            })),
            },
            };
            };
            };
            };
            };
            };
            };
        #[cfg(test)]
        #[expect(
        &self,
        &self.shared.settled
        (!host.needs_a_group.get()).then_some(())?;
        ((rather, at, it.site.1), it.site, open)
        (id_of, named): (&dyn Fn(u32) -> BinderId, &[bool]),
        (left_out, begins): (&[(usize, &LeftOut)], usize),
        (limits.max_steps, limits.stack) = (limits.max_steps.min(STEPS), self.seen.stack());
        (place, level_names): (Place, Vec<std::sync::Arc<str>>),
        (seen, shared): (Seen<'a>, &'a Shared),
        (self.level_names.len() < antt_values::FIRST_BLANK as usize).then_some(())?;
        (t, depth): (TmId, u32),
        (variables, are_all, public, instances, matched).hash(&mut asked);
        )
        )]
        // (a refusal's words aren't shown, so they must not claim short names)
        // (an entry that nothing names is defined, so that no blank is made over it)
        // (an item of the blocks is applied to their variables)
        // (if a type is unknown every entry is hashed, since the print may not need that variable)
        // A λ in front of the text binds each word, and the prelude's `Path`. Words for items are replaced after scope checking. A constructor can stand in a case, so it is
        // imported from a table with one row for each word instead.
        above_blocks: Vec::new(),
        ambient.inspect(|it| self.seen.instances_are_read(it.instances.clone()));
        around: Around,
        binders: binders.into(),
        crate::names::branded(|brand| {
        for &(clause, at) in &around.assumed {
        for (k, word) in words.iter().enumerate() {
        for (l, kind) in around.kinds.iter().enumerate() {
        here,
        if BY_THE_RULE.get() {
        if open.iter().any(|m| !told.contains(m)) {
        if trial.looks_up || words.iter().any(at_the_blocks) {
        is_small(ts, t) && {
        let (body, left_out) = trial.text(NAMES, LABELS)?;
        let (mut src, mut ids) = ("λ Path".to_string(), Vec::new());
        let (ts, (_, globals, rec)) = (self.seen.terms(), self.seen.parts());
        let (ts, depth, around) = (self.seen.terms(), depth as u32, &self.around);
        let (ts, mut fit) = (self.seen.terms(), true);
        let (ts, mut met) = (self.seen.terms(), vec![false; self.around.kinds.len()]);
        let all = Vec::from_iter(each.chain(faces.iter().map(|it| it.0)).chain([t]));
        let ambient = trial.looks_up.then_some(&self.around.ambient);
        let Ambient {
        let at_the_blocks = |it: &Word| matches!(it, Word::AtTheBlocks(_) | Word::Shared(_));
        let begins = src.len();
        let by_level = ts.rebuild_free_vars::<()>(t, &mut |ts, _, i, _| {
        let candidates = match ambient {
        let each = entries
        let ended = crate::values::in_a_task(self.seen, limits, |m| {
        let entries: Vec<_> = (0..depth as usize).map(entry).collect::<Option<_>>()?;
        let entry = |l: usize| match (self.around.kinds[l], self.around.entries[l]) {
        let faces = Vec::from_iter(faces);
        let felt = |it: Limit| {
        let heads: Vec<Option<Head>> = words.iter().map(|it| self.head(*it)).collect();
        let host = crate::session::host::Host::apart(self.seen, text.1, &self.place.blocks);
        let instances = candidates
        let levels = (self.level_names.iter().zip(0..))
        let levels: Vec<_> = levels.collect();
        let mut asked = std::hash::DefaultHasher::new();
        let mut faces = self
        let mut limits = globals.limits();
        let mut look = |form| match form {
        let mut named = Vec::from_iter(0..self.place.blocks.params().min(depth));
        let mut named = Vec::new();
        let mut number = std::hash::DefaultHasher::new();
        let mut words = trial.words.clone();
        let named = self.with_all_they_name(named);
        let named = self.with_all_they_name(named)?;
        let none = ts.fields(&[]);
        let number = |t: Option<TmId>| t.map(|t| self.number(t));
        let params = self.place.blocks.params().min(depth);
        let path = BinderId::at(Span::new("λ ".len(), src.len()));
        let paths = antt_text::copy::Referent::Def(self.seen.definition_met("Prim.Path")?);
        let paths = self.head(Word::Item(paths))?;
        let rather = [it.is_hindered, within, it.of_an_operator];
        let read = (self.seen).supposing_apart(|| self.read(trial, t, depth as u32));
        let read = ended.or_noted(rec)?;
        let Some(left) = self.shared.left.get().checked_sub(1) else {
        let stack = self.seen.stack();
        let unfolds = !self.place.symbols.is_empty() && faces.next_if(|it| it.1 == 0).is_some();
        let unnamed = instances.clone().map(|l| Word::Variable(*l));
        let variable = |it: &Word| match it {
        let variables = candidates.as_ref().map(|it| &it.0);
        match tm {
        named.extend(around.ambient.candidates.iter().flat_map(|it| &it.0));
        named.extend(words.iter().filter_map(variable));
        names: names.collect(),
        not_admitted: Vec::new(),
        number(by_level.ok()).hash(&mut asked);
        number.finish()
        public: ambient.public,
        read.unwrap_or(Reading::Untried)
        read: ambient.instances.clone(),
        ReadsAgain {
        self.around.ambient.are_all
        self.around.ambient.matched.contains(&level)
        self.may_read(t).then_some(())?;
        self.shared.left.set(left);
        self.trees.borrow_mut().term(t).hash(&mut number);
        Shared {
        Some(
        Some(asked.finish())
        Some(match word {
        Some(met)
        src.push_str(". ");
        src.push_str(&body);
        super::derived::free_levels(self.seen.terms(), t, depth, &mut |l| named.push(l));
        super::derived::free_levels(ts, t, depth, &mut |l| named.push(l));
        text: (crate::scope::Toks<'_>, &Ast, TmRef),
        use antt_refiner::Reread;
        use antt_text::copy::Referent;
        use crate::message::antt_syntax::{LABELS, NAMES};
        while let Some(l) = todo.pop() {
        words.extend(unnamed.filter(|it| !trial.words.contains(it)));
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
        } = &around.ambient;
        })
        })
        });
        });
        };
        };
        };
        };
        };
        };
    #[allow(clippy::type_complexity)]
    ) -> Option<Reading> {
    ) -> ReadsAgain<'a> {
    /// `candidates` are all that a look-up has here
    /// as [`super::NfSpec::assumed`]
    /// By level, whether it is one of these variables or one that their types and values name. `None`: the type of one is not known.
    /// by level: the type, if it is known, and the value, each over the levels below
    /// how many of [`READINGS`] are left
    /// no print is read back, so that a test sees the rule
    /// other modules read the text
    /// the entries of the blocks' parameters that were read for hovers, by level
    /// the levels of what the `elim`s around match on, which their cases may not use
    /// the steps that reading entries again has taken
    /// What `word`, which is no variable, stands for at the head of a term.
    /// What a look-up of an instance may find: variables, by their levels, and definitions. `None`: a later task cannot repeat it.
    /// what a look-up reads
    /// Whether `t` is small, and another task can evaluate it.
    ambient: &Ambient,
    Ast, BinderId, BinderKind, GlobalId, Head, LamBinder, Passes, PatHead, Tm, TmRef,
    ast.set_instances(crate::ast::Instances {
    ast: &mut Ast,
    blanks.sort_by_key(|it| it.0);
    fn asked(&self, t: TmId, depth: usize) -> Option<u64> {
    fn default() -> Shared {
    fn elaborated(
    fn is_barred(&self, level: u32) -> bool {
    fn knows_the_instances(&self) -> bool {
    fn number(&self, t: TmId) -> u64 {
    fn reads(&self, trial: &Trial, t: TmId, depth: usize) -> Reading {
    fn settled(&self) -> &Settled {
    for (_, site, open) in blanks {
    for tm in ast.terms() {
    found: impl Iterator<Item = (&'l (usize, &'l LeftOut), bool, Vec<u32>)>,
    let (mut wanted, mut told) = (Vec::new(), Vec::new());
    let here = crate::ast::InScope {
    let mut blanks: Vec<(_, _, Vec<u32>)> = found.map(turn).collect();
    let name = |(g, passes): &(GlobalId, Passes)| Tm::Head(Head::Global(*g, passes.clone()));
    let names = named.iter().map(|it| ast.push(Span::default(), name(it)));
    let turn = |(&(at, it), within, open): (&(usize, &LeftOut), bool, _)| {
    mut binders: crate::hash::Set<BinderId>,
    named: &[(GlobalId, Passes)],
    pub ambient: Ambient,
    pub assumed: Vec<(TmId, u32)>,
    pub entries: Vec<Entry>,
    pub kinds: Vec<LevelKind>,
    pub(crate) are_all: bool,
    pub(crate) around: Around,
    pub(crate) candidates: Option<(Vec<u32>, Vec<(GlobalId, Passes)>)>,
    pub(crate) fn head(&self, word: Word) -> Option<Head> {
    pub(crate) fn may_read(&self, t: TmId) -> bool {
    pub(crate) fn new(
    pub(crate) fn read(&self, trial: &Trial, t: TmId, depth: u32) -> Option<Reading> {
    pub(crate) fn with_all_they_name(&self, mut todo: Vec<u32>) -> Option<Vec<bool>> {
    pub(crate) instances: crate::records::Read,
    pub(crate) left: Cell<u32>,
    pub(crate) level_names: Vec<std::sync::Arc<str>>,
    pub(crate) matched: Vec<u32>,
    pub(crate) parameters: RefCell<Map<u32, Entry>>,
    pub(crate) place: Place,
    pub(crate) public: bool,
    pub(crate) seen: Seen<'a>,
    pub(crate) settled: Settled,
    pub(crate) shared: &'a Shared,
    pub(crate) spent: Cell<u64>,
    pub(crate) static BY_THE_RULE: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    pub(crate) trees: RefCell<Walk<'a>>,
    super::termmap::size_at_most(ts, t, 4096).is_some()
    toks: &crate::token::Tokens,
    wanted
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
#[cfg(test)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
) -> Vec<Site> {
) {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! Reads a printed type back, to find which of its implicit arguments have to be written (`antt_text::copy::Copier::asking`; spec §7.2).
//! The print goes through the parser, the scope checker and the elaborator, as the type of a `let` at the place would.
/// For each open blank, one argument whose value holds it. Preferred, in order: one that can be written, one that is the blank itself, one of no operator, the outermost.
/// How many readings the goals of one declaration may take. Its hovers have as many, and each context that is read for one counts.
/// Tells `ast` what a look-up in it may find: the variables `binders`, those that the text binds in `⦃ ⦄`, and the definitions `named`.
/// The context of a goal's record or a hover, for another run of the core that elaborates text in it.
/// The reader of the prints in one context.
/// The steps that one reading may take.
/// What the elaborator goes by at the place, beside the context.
/// What the readers of one declaration's goals, or of its hovers, share.
/// Whether `t` is small enough, as a tree, to be read back or to stand in the context of a reading.
const STEPS: u64 = 100_000;
fn one_for_each<'l>(
fn with_instances(
impl Default for Shared {
impl Reader for ReadsAgain<'_> {
impl<'a> ReadsAgain<'a> {
pub(crate) const READINGS: u32 = 1024;
pub(crate) struct Ambient {
pub(crate) struct Around {
pub(crate) struct ReadsAgain<'a> {
pub(crate) struct Shared {
pub(crate) type Entry = (Option<TmId>, Option<TmId>);
pub(super) fn is_small(ts: &antt_terms::syntax::Terms, t: TmId) -> bool {
thread_local! {
use antt_terms::syntax::{Tm as K, TmId};
use antt_text::copy::{Reader, Reading, Settled, Site};
use antt_text::show::trial::{LeftOut, Trial, Word};
use crate::ast::{
use crate::fillings::tree::{Walk, unrenamed};
use crate::hash::Map;
use crate::scope::{GlobalKind, GlobalTable, Import};
use crate::span::Span;
use std::cell::{Cell, RefCell};
use std::hash::{Hash, Hasher};
use super::by_number::ByNumber;
use super::error::Limit;
use super::seen::Seen;
use super::{LevelKind, Place};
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
};
