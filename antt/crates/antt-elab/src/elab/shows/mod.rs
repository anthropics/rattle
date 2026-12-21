// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the core has found, shown in words: contexts with their display names, goals, hovers, refusals.

pub(crate) use super::*;
pub(crate) mod blanks_bound_once;
mod call_words;
pub(crate) mod cubical;
pub(crate) mod decl;
pub(crate) mod kcx;
pub(crate) mod lift;
mod lookup;
pub(crate) mod meta;
pub(crate) mod read_again;
pub(crate) mod refused;
mod shown_as_variables;
pub(crate) mod shown_helpers;
mod suggests;
mod tactic;
pub(crate) mod term;
pub(crate) mod tidy;
pub(crate) mod told;
use kcx::*;
pub(crate) use kcx::{Env, KCxt, Lvl, Reader, Theory, Val, View, view, view_unless_defined};
pub(crate) mod matches_sem;
mod patterns;
pub(crate) mod unfold;
pub(crate) mod unify;
pub(crate) mod written_out;
use crate::ast::{self, ArgLabel, Ast, BinderId, GlobalId, ImplicitBinder, TmRef};
use crate::hash::{Map, Set};
use crate::message::{Part, Parts};
use crate::span::Span;
use crate::token::{TokIx, Tokens};
use crate::values::lets::{ByPlaces, LetsHere, Variables};
use antt_terms::level::{Level as KLevel, LevelParam};
use antt_terms::syntax::{DataId, DefId, Name, RecordId, SortRef, Terms, Tm, TmId};
use error::{EResult, ElabError, ElabErrorKind};
use std::rc::Rc;

impl<'a> Elab<'a> {
    /// [`seen::Seen::data_read`].
    pub fn data_read(&self, id: DataId) -> Option<&'a antt_terms::data::DataDecl> {
        self.seen.data_read(id)
    }

    /// [`seen::Seen::copier`], also told what hides an item of the module at this declaration ([`Place`]).
    #[expect(
        clippy::disallowed_methods,
        reason = "as Seen::copier: each caller says why it needs no read, or calls Seen::printed"
    )]
    pub(crate) fn copier(&self) -> antt_text::copy::Copier<'a> {
        self.seen.at_place(self.seen.copier(), &self.place())
    }

    /// [`Place`], of this declaration.
    pub(crate) fn place(&self) -> Place {
        Place {
            where_names: self.where_names.clone(),
            declared: self.declared.clone(),
            blocks: self.modules.clone(),
            level_bounds: self.level_bounds.clone(),
            opened: self.opened_here().clone(),
            symbols: self.body_symbols.borrow().clone(),
            read: self.bodies_read.clone(),
            written: Default::default(),
            variables: Default::default(),
            unnameable: Default::default(),
            helpers: Default::default(),
            metas: self.metas.numbers(),
            untried: false,
            supposes: true,
            calls_stay: false,
            named_bare: self.named_bare.clone(),
        }
    }

    /// Brings [`Elab::bodies_read`] up to date. Called where something is about to be shown.
    pub(crate) fn note_reads(&self, st: &mut Reader<'_, '_>) {
        self.bodies_read.note(&st.reads());
    }

    /// [`Self::opened`] and [`Self::where_names`], for the display's question about a binder's name ([`kept_from_an_unwritable_binder`]).
    pub(crate) fn brought_here(&self) -> BroughtHere {
        use std::sync::Arc;
        let mut last = self.brought_last.borrow_mut();
        let same = |it: &BroughtHere| {
            Arc::ptr_eq(&it.opened, self.opened_here())
                && Arc::ptr_eq(&it.where_names, &self.where_names)
        };
        let new = || BroughtHere {
            opened: self.opened_here().clone(),
            where_names: self.where_names.clone(),
            words: Default::default(),
        };
        let it = last.take().filter(same).unwrap_or_else(new);
        last.insert(it).clone()
    }

    /// Sets [`Self::where_names`] and [`Self::where_arenas`] from the clauses of the functions that this elaborator is for. To be called before
    /// any of them is elaborated.
    pub fn read_where_names(
        &mut self,
        functions: impl Iterator<Item = &'a [crate::scope::Clause]>,
    ) {
        let functions: Vec<_> = functions.collect();
        self.where_names = where_names(|name| self.text(name), functions.iter().copied());
        let mut todo = functions;
        while let Some(clauses) = todo.pop() {
            for g in clauses.iter().flat_map(|c| &c.where_) {
                self.where_arenas.push(&g.ast);
                if let crate::scope::ScopedKind::Function { clauses, .. } = &g.kind {
                    todo.push(clauses);
                }
            }
        }
    }

    /// A kernel item's name as a sentence about this declaration states it, ready to stand between backticks: as a term that is printed about the
    /// declaration would write it. An item of the module being checked is bare, unless the group binds a variable of that name somewhere. An item that the header
    /// brings is written in the best way that the header gives and that no `where`-bound function hides. (A way whose first name the group's text
    /// binds anew somewhere is none while the group is checked: `Admit::rebinds`.) Any other is whole ([`Self::whole_name_said`]), or, where no path
    /// leads to its module, stated through a module that passes it on or in the mark.
    pub fn said(&self, name: &str) -> Said {
        self.stated(None, name)
    }

    /// [`Self::said`] for a sentence about a place whose context is `cx`, of an item that the reader did not write
    /// there (the data type that owns a constructor, the record type of a value). Where a variable that can be
    /// written there hides a way to write it, or that way's first segment, the next way counts too, as in a term that
    /// is printed there.
    pub fn said_in(&self, cx: &Cx, name: &str) -> Said {
        self.stated(Some(cx), name)
    }

    /// [`Self::said`] of an item that the asker holds, and not its name alone. So the ways that go down from a module's start count too, as they do in a term that is
    /// printed: `Q.T.Below` for what is derived for `T`, `Z.K.x` under `use lib as Z`.
    pub(crate) fn said_of(&self, item: KernelRef, name: &str) -> Said {
        use antt_text::copy::Referent;
        let item = match item {
            KernelRef::Def(d) | KernelRef::Sealed(d) | KernelRef::Field(d) => Referent::Def(d),
            KernelRef::Sort(s) => Referent::Sort(s),
            KernelRef::Con(c) => Referent::Con(c),
            KernelRef::Record(r) => Referent::Record(r),
            _ => return self.said(name),
        };
        // (Two constructors that share a name share their whole name, and the header's texts go by that name: so each of them may be the other's. Such a one is written
        // behind its data type, as in a term that is printed. So is one that no path leads to, if its type is passed on.)
        if let Referent::Con(c) = item
            && (self.seen.con_shares_its_name(c)
                || self.said_by_the_ways_to(item, name).is_a_mark())
            && let Some(decl) = self.data_read(c.data)
        {
            let sort = decl.con(c).sort;
            let its_type = antt_terms::syntax::SortRef { data: c.data, sort };
            let behind =
                self.said_by_the_ways_to(Referent::Sort(its_type), &decl.sorts[sort as usize].name);
            let own = name.rsplit('.').next().unwrap_or(name);
            if !behind.is_a_mark() {
                return Said::ready(format!("{behind}.{}", crate::names::shown(own)));
            }
            let (place, first) = (self.place(), antt_text::show::first_name);
            let free =
                |it: &&str| !(self.seen).means_something_of_the_declaration(&place, first(it));
            let mut texts = (self.seen).texts_before_a_constructor(&decl.sorts[sort as usize].name);
            let text = texts.find(free).map(Into::into);
            if let Some(text) =
                text.or_else(|| self.seen.by_a_line(&place, Referent::Sort(its_type)))
            {
                return Said::ready(crate::names::shown(&format!("{text}.{own}")).into_owned());
            }
            if let Some(antt_text::show::Spelling::OutOfReach(ways)) =
                self.seen.out_of_reach(&decl.sorts[sort as usize].name)
                && let Some(way) = ways.first()
            {
                return Said::ready(self.whole_name_said(&format!("{}.{own}", way.path())));
            }
        }
        self.said_by_the_ways_to(item, name)
    }

    /// [`Self::said_of`], but for what it does for a constructor that shares its name.
    fn said_by_the_ways_to(&self, item: antt_text::copy::Referent, name: &str) -> Said {
        use antt_text::show::Spelling;
        let (ways, own) = self.seen.ways_to(item, name);
        let place = self.place();
        // ([`Self::free_way`]'s test, with no context: so whatever the declaration binds anywhere counts)
        let bound = |text: &str| self.seen.means_something_of_the_declaration(&place, text);
        let free = ways.into_iter().find(|way| {
            let text = way.text(name);
            let first = antt_text::show::first_name(&text);
            !bound(&text) && !bound(first)
        });
        match free {
            // (What follows a qualifier for a module above the item's own goes down through modules, and a `mod` line on the way may be private: asked as for a term.)
            Some(Spelling::Behind(_, from))
                if own.is_some_and(|own| own > from) && self.seen.out_of_reach(name).is_some() =>
            {
                self.said(name)
            }
            Some(way) => Said::ready(crate::names::shown(&way.text(name)).into_owned()),
            None => self.said(name),
        }
    }

    fn stated(&self, cx: Option<&Cx>, name: &str) -> Said {
        use antt_text::show::Spelling;
        if let Some(text) = self.free_way(cx, name) {
            return Said::ready(crate::names::shown(text).into_owned());
        }
        // (as in a term: where no path leads from this module to the item's own, it is stated through a module that passes it on, or in the mark)
        match self.seen.out_of_reach(name) {
            Some(Spelling::Through(path)) => Said::ready(self.whole_name_said(&path)),
            Some(Spelling::OutOfReach(_)) => Said(self.seen.out_of_reach_mark(name), true),
            _ => Said::ready(self.whole_name_said(name)),
        }
    }

    /// The whole name `name` of a kernel item, or a whole path that stands for one, as a sentence about this declaration states it: behind `package.` where something nearer than the libraries is
    /// spelled like its first segment, as in a term that is printed here ([`seen::Seen::hides_a_library`]). The question is listed as read.
    pub(crate) fn whole_name_said(&self, name: &str) -> String {
        let name = &*self.seen.by_the_mounts(name);
        let hidden = (name.split_once('.'))
            .is_some_and(|(first, _)| self.seen.hides_a_library(&self.place(), first));
        match hidden {
            true => crate::names::written_behind_package(name),
            false => crate::names::shown(name).into_owned(),
        }
    }

    /// The best of the texts that stand for the kernel item `name` in this module ([`antt_text::show::Home::texts`]) that is hidden by no variable which
    /// can be written at a place whose context is `cx` (with no `cx`: by none that the group binds anywhere), and by no `where`-bound function.
    /// Such a one hides a text that a reader takes for it, or whose first segment a reader does.
    fn free_way<'n>(&self, cx: Option<&Cx>, name: &'n str) -> Option<&'n str>
    where
        'a: 'n,
    {
        let variables: Vec<_> = (cx.into_iter())
            .flat_map(|cx| cx.writable(self).into_iter().flatten())
            .chain((cx.into_iter()).flat_map(|cx| cx.reach().bound_with_no_entry()))
            .map(|n| self.terms().name_str(n))
            .collect();
        let bound = |text: &str| {
            self.where_names.iter().any(|n| **n == *text)
                || variables.iter().any(|n| **n == *text)
                || (cx.is_none() && self.seen.the_group_binds(text))
        };
        (self.seen.texts(name)).find(|text| {
            let first = antt_text::show::first_name(text);
            !bound(text) && !bound(first)
        })
    }

    /// The spelling by which a text can name the kernel item `name` at a place whose context is `cx`. `None` if it is neither declared in
    /// this module nor given a spelling by a `use` line, or if a variable that can be written there, a `where`-bound function, or something else that a
    /// reader takes its first name for, hides each such spelling or its first segment ([`Self::said_in`]'s test).
    pub(crate) fn can_write<'n>(&self, cx: &Cx, name: &'n str) -> Option<&'n str>
    where
        'a: 'n,
    {
        // (A dotted text that no `use` line gave is one that antt made under a declaration of this module, `ve.@3`, `f.@where.go`, and no text can
        // write it.)
        let own = self.seen.in_its_block(name);
        (self.free_way(Some(cx), name)).filter(|text| {
            !(self.seen.short(name).ends_with(text) && text.ends_with(own) && own.contains('.'))
        })
    }

    /// Why sort `s` has no derived definition (§6.7), as a clause that
    /// reads after the sort's name ("`Y` …"), with which case it is. Two families, told apart
    /// by the declaration's shape — the test derived.rs applies when it decides what to generate:
    /// the signature does not QUALIFY (a higher inductive type or one declared with
    /// one: nothing; or its host asked for none, and its entry is empty), or it qualifies — and then its
    /// generated definitions were REFUSED when it was declared (that declaration's own error says
    /// which and why), since an admitted qualifying signature gets its entry at once
    /// (`session::admit`) and an import's or a cached module's entry travels with it.
    pub fn underived(&self, s: SortRef) -> (UnderivedWhy, String) {
        let Some(decl) = self.data_read(s.data) else {
            return (
                UnderivedWhy::Refused,
                "was not admitted, so nothing is derived for it".into(),
            );
        };
        let higher = decl.cons.iter().any(|c| c.dims != 0);
        if higher {
            return (UnderivedWhy::Shape, "is a higher inductive type, or declared together with one, and nothing is derived for those — no `NoConfusion`, congruences or `Below`".into());
        }
        if self.seen.derived_read(s).is_some() {
            return (UnderivedWhy::Shape, "was declared by a program that asked for no derived definitions (`no_confusion`, `Below` and their like)".into());
        }
        // the signature qualifies: its definitions were generated and refused
        (UnderivedWhy::Refused, "had its derived definitions refused when it was declared — that declaration's own error says which and why — so none of them can be used".into())
    }

    /// [`seen::Seen::record_read`].
    pub fn record_read(
        &self,
        id: antt_terms::syntax::RecordId,
    ) -> Option<&'a antt_terms::record::RecordDecl> {
        self.seen.record_read(id)
    }

    /// [`seen::Seen::def_read`].
    pub fn def_read(&self, id: DefId) -> Option<seen::DefIface<'a>> {
        self.seen.def_read(id)
    }

    /// [`seen::Seen::def_body_read`].
    pub fn def_body_read(&self, id: DefId) -> Option<&'a antt_terms::globals::DefBody> {
        self.seen.def_body_read(id)
    }

    /// [`seen::Row`]'s `module.shared_with`, asked with this declaration's blocks.
    pub fn module_prefix_of(&self, gl: &seen::Row<'_>) -> Option<(u32, u32)> {
        gl.module.shared_with(&self.modules)
    }

    /// How many of the leading parameters of `gl` a name that passes `passes` stands applied to, unwritten.
    pub(crate) fn parameters_passed(&self, gl: &seen::Row<'_>, passes: &ast::Passes) -> u32 {
        (self.seen.terms_given(gl, passes))
            .unwrap_or_else(|| self.module_prefix_of(gl).map_or(0, |it| it.1))
    }

    /// The type AS DECLARED of the definition that a row stands for, sealed or not: of a sealed constant
    /// `c : A [ψ ↦ u]` that is `A`. Lists an interface read.
    pub(crate) fn declared_type(&self, kernel: KernelRef) -> Option<TmId> {
        match kernel {
            KernelRef::Def(d) => Some(self.def_read(d)?.ty),
            KernelRef::Sealed(c) => Some(self.seal(c).0),
            _ => None,
        }
    }

    /// The parts `A`, `ψ`, `u` of the sealed constant `c`'s type `A [ψ ↦ u]`, as the kernel holds them (over `c`'s own
    /// level parameters). Lists an interface read.
    pub(crate) fn seal(&self, c: DefId) -> (TmId, TmId, TmId) {
        let ty = self.def_read(c).expect("a row's constant is admitted").ty;
        match self.terms().get(ty) {
            Tm::SubTy(a, psi, u) => (a, psi, u),
            other => {
                unreachable!("a sealed constant's type is written as a subtype, not {other:?}")
            }
        }
    }

    /// Records that this declaration's text mentions the sealed constant `c`, for [`Elab::shut_here`].
    pub(crate) fn met_sealed(&mut self, c: DefId) {
        if !self.sealed_met.contains(&c) {
            self.sealed_met.push(c);
        }
    }

    /// Whether `def` equals its body where `cx` stands. `sealed`: it is a sealed constant. An axiom has no body, and unfolds nowhere; every
    /// other definition that is not sealed unfolds.
    pub(crate) fn unfolds_here(&self, cx: &Cx, def: DefId, sealed: bool) -> bool {
        let holds = |d: &DefId| cx.k.theory().holds(*d);
        match sealed {
            true => self.guard_of(def).iter().all(holds),
            false => !self.seen.is_an_axiom(def),
        }
    }

    /// If the sealed constant `c` is one of several functions of an abstract `mutual` block: all of them; else none. Read off the name of the block's symbol.
    fn block_as_data(&self, c: DefId) -> Vec<crate::matter::NamedItem> {
        let members = || {
            let Tm::CofSym(symbol) = self.terms().get(self.seal(c).1) else {
                return None;
            };
            let (symbol, own) = (
                self.def_read(symbol)?.name.clone(),
                self.def_read(c)?.name.clone(),
            );
            let (home, members) = symbol_members(&symbol)?;
            // (an `abbrev` with a line has the line's symbols for its face, and those are other definitions')
            if !members.contains(&own.strip_prefix(home)?) || members.len() < 2 {
                return None;
            }
            Some(
                (members.iter())
                    .map(|m| self.named_bare(m, Some(&format!("{home}{m}"))))
                    .collect(),
            )
        };
        members().unwrap_or_default()
    }

    /// Names each definition in `terms`, and each of `also`, that was admitted without its body, since it or its `mutual` block has holes. Under
    /// `--allow-holes` it stands by its signature alone, so no `unfolding` line makes it compute. `cx`: the refusal's context, used to spell the names; `None` where
    /// it is not at hand. (Out of line: it is for a refusal.)
    #[cold]
    #[inline(never)]
    fn holed_among_these(&self, cx: Option<&Cx>, terms: &[TmId], also: &[DefId]) -> error::Legend {
        let mut met: Vec<DefId> = also.to_vec();
        self.terms().for_each_reachable(terms, |_, node| {
            if let Tm::Def(d, _) = node {
                met.push(d);
            }
        });
        let (definitions, refused) = self.those_that_stand_in(cx, met);
        if definitions.is_empty() {
            return error::Legend::default();
        }
        let said = crate::matter::reason::Clause::StandBySignature {
            definitions,
            refused,
        };
        error::Legend::of(said, Vec::new())
    }

    /// Puts in front of a tactic's refusal the definitions that stand by their signatures and whose bodies the declaration's check has asked for. No step is counted.
    fn say_what_the_call_could_not_compute(
        &self,
        cx: &Cx,
        met: Vec<DefId>,
        refusal: &mut ElabError,
    ) {
        let (definitions, refused) = self.those_that_stand_in(Some(cx), met);
        if !definitions.is_empty() {
            let added = crate::matter::Added::TheCallCouldNotComputeWith {
                definitions,
                refused,
            };
            (refusal.message).adding(|| Some(added.clone()), |message| added.apply(message));
        }
    }

    /// Those of `met` that stand by their signatures, by name, and whether the body of one was refused.
    fn those_that_stand_in(
        &self,
        cx: Option<&Cx>,
        met: Vec<DefId>,
    ) -> (Vec<crate::matter::NamedItem>, bool) {
        // (each with its name between backticks, by which they are told apart and put in order, as they were when the names were strings)
        let mut holed: Vec<(String, crate::matter::NamedItem)> = Vec::new();
        let refused = met.iter().any(|d| self.seen.stands_in_refused(*d));
        for d in met {
            if self.seen.stands_by_its_signature(d).is_some()
                && let Some(def) = self.def_read(d)
            {
                // (as a term that is printed here names it: two modules may each declare that name, and a variable may hide it)
                let item = self.named_as_stated(cx, def.name);
                let name = format!("`{}`", item.spelled());
                if !holed.iter().any(|(other, _)| *other == name) {
                    holed.push((name, item));
                }
            }
        }
        holed.sort_by(|one, other| one.0.cmp(&other.0));
        (holed.into_iter().map(|(_, item)| item).collect(), refused)
    }

    /// A refusal that compares two values or two types, with [`Self::holed_among_these`] of the terms behind its printed sides: a definition that does not
    /// compute may be all that keeps them apart. Only the `_capped` prints fill `printed`, and a side too large to show is not in it. `values`: the two sides, which
    /// were compared at `ty` (`None`: they are types). What they are stuck on where they differ counts too ([`Self::assumed_where_they_differ`]): a side may reach such a
    /// definition through another one, and further in than its head, `suc (g m)` with `g m = unW (wr m)`.
    ///
    /// `refuse` makes the refusal around its closing clause, `why`; the note is put after that clause. If the sides are stuck on a definition that was refused, that is said in front.
    ///
    /// (Not inlined: its locals would enlarge its callers' stack frames, which repeat at each level of a nested term.)
    #[cold]
    #[inline(never)]
    pub(crate) fn noting_what_has_holes(
        &self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        shown: &ShownMetas,
        (ty, values): (Option<Val>, [Val; 2]),
        why: impl Into<error::Why>,
        refuse: impl Fn(error::Legend) -> ElabError,
    ) -> ElabError {
        let why = why.into().clause();
        if !self.seen.something_stands_by_its_signature() {
            return refuse(why);
        }
        let printed: Vec<TmId> = shown.printed.iter().map(|(t, _)| *t).collect();
        let stuck_on = match self.seeks {
            false => Vec::new(),
            true => {
                let [a, b] = values.map(|v| cx.k.here(st, v));
                let ty = ty.map(|v| cx.k.here(st, v));
                self.assumed_where_they_differ(cx.lvl(), st, ty, [a, b])
            }
        };
        let (definitions, refused) = self.those_that_stand_in(Some(cx), stuck_on.clone());
        if !refused || definitions.is_empty() {
            return refuse(why.then(self.holed_among_these(Some(cx), &printed, &stuck_on)));
        }
        let (mut refusal, added) = (
            refuse(why),
            crate::matter::Added::TheCallCouldNotComputeWith {
                definitions,
                refused,
            },
        );
        (refusal.message).adding(|| Some(added.clone()), |message| added.apply(message));
        refusal
    }

    /// Names each sealed constant that this declaration's text mentioned, that appears in `terms` and that does not unfold under `at`,
    /// with what to do about it; if `omega_is_named`, not an operation that `omega` reads. Empty when there is none.
    fn shut_here(
        &self,
        (cx, at): (&Cx, &Theory),
        terms: &[TmId],
        omega_is_named: bool,
    ) -> error::Legend {
        let mut met = self.shut_in_terms(at, terms, |d| self.sealed_met.contains(&d));
        let read = |d| (self.def_read(d)).is_some_and(|it| crate::report::omega_reads(it.name));
        met.retain(|d| !(omega_is_named && read(*d)));
        self.shut_among(cx, &met).0
    }

    /// The sealed constants in `terms` that `count` and do not unfold under `at`.
    pub(super) fn shut_in_terms(
        &self,
        at: &Theory,
        terms: &[TmId],
        count: impl Fn(DefId) -> bool,
    ) -> Vec<DefId> {
        let holds = |s| at.holds(s);
        let mut met = Vec::new();
        self.terms().for_each_reachable(terms, |_, node| {
            if let Tm::Def(d, _) = node
                && !met.contains(&d)
                && count(d)
                && (self.seen.row_of_kernel(&[KernelRef::Sealed(d)])).is_some()
                && !self.guard_of(d).into_iter().all(holds)
            {
                met.push(d);
            }
        });
        met
    }

    /// [`Self::shut_here`] for an error whose terms were not written out ([`NOT_SHOWN`]), so that there is nothing to look through: of all the
    /// sealed constants that this declaration's text has mentioned so far. Those of them that do not unfold here and that this module
    /// may unfold are in the error as data too ([`error::Related::Abstract`]): what the refusal MAY wait on, for a trial run to try.
    /// Empty where those are more than [`TRIED_AT_MOST`]: a list of every lemma of a long proof points at nothing,
    /// and one trial run would unfold them all at once.
    pub(crate) fn shut_among_all_mentioned(&self, cx: &Cx) -> error::Legend {
        let (said, could_unfold) = self.shut_among(cx, &self.sealed_met);
        if could_unfold.len() > TRIED_AT_MOST {
            return error::Legend::default();
        }
        let asked = (could_unfold.iter().filter_map(|d| self.def_read(*d)))
            .map(|def| error::Related::Abstract {
                definition: def.name.to_string(),
            })
            .collect();
        match said.is_empty() {
            true => error::Legend::default(),
            false => said.naming(asked),
        }
    }

    /// In a signature no trial runs, so the refusal names the definitions.
    pub(crate) fn asking_to_unfold(
        &self,
        cx: &Cx,
        mut refusal: ElabError,
        met: &[DefId],
    ) -> ElabError {
        let mut named = Vec::new();
        for &d in met {
            let Some((definition, may)) = self.sealed_as(d) else {
                continue;
            };
            let it = error::Related::Abstract {
                definition: definition.to_string(),
            };
            if refusal.related.contains(&it) {
                continue;
            }
            if may && self.signature_state.is_none() {
                named.push(self.named_as_stated(Some(cx), &definition));
            }
            if may || self.opens_with_its_line(cx, d).is_some() {
                refusal.related.push(it);
            }
        }
        if !named.is_empty() {
            let added = crate::matter::Added::what_a_signature_may_wait_on(named);
            (refusal.message).adding(|| Some(added.clone()), |message| added.apply(message));
        }
        refusal
    }

    /// If `d` is a sealed constant: its whole name, and whether this module may unfold it. It is read for a refusal alone.
    fn sealed_as(&self, d: DefId) -> Option<(std::sync::Arc<str>, bool)> {
        self.seen.for_a_refusal_alone(|seen| {
            let row = seen.row_of_kernel(&[KernelRef::Sealed(d)])?;
            let whole = seen.def_read(d)?.name;
            let may = row.unfoldable || at_home(whole, row.name, seen.prefix());
            Some((whole.clone(), may))
        })
    }

    /// `def` counts as a lemma unless its declared type ends in a universe, a bare variable, or a data type with a constructor and no index.
    pub(crate) fn computes_under_a_line(&self, cx: &Cx, def: DefId) -> Option<bool> {
        let ts = self.terms();
        let a_function = self.seen.for_a_refusal_alone(|seen| {
            let mut end = ts.get(seen.def_read(def)?.ty);
            while let Tm::SubTy(t, ..) | Tm::Pi(_, _, t) = end {
                end = ts.get(t);
            }
            let bare = matches!(end, Tm::Var(_) | Tm::Type(_));
            while let Tm::App(f, _) = end {
                end = ts.get(f);
            }
            let of_values = match end {
                Tm::DataTy(s, _) => {
                    let sort = &seen.data_read(s.data)?.sorts[s.sort as usize];
                    sort.nindices == 0 && !sort.cons.is_empty()
                }
                _ => bare,
            };
            Some(of_values && !seen.is_an_axiom(def) && seen.stands_by_its_signature(def).is_none())
        });
        match self
            .sealed_as(def)
            .filter(|_| !self.unfolds_here(cx, def, true))
        {
            _ if a_function != Some(true) => None,
            Some((_, may)) => (may && self.signature_state.is_some()).then_some(true),
            None => Some(false),
        }
    }

    /// Names each of the sealed constants `met` that does not unfold in `cx`, with what to do about it; and those of them that this module
    /// may unfold. Empty when there is none.
    fn shut_among(&self, cx: &Cx, met: &[DefId]) -> (error::Legend, Vec<DefId>) {
        use crate::matter::NamedItem;
        use crate::matter::reason::{Clause, OfAModule, Shut};
        let holds = |d: &DefId| cx.k.theory().holds(*d);
        let mut could_unfold = Vec::new();
        // (each beside the text by which it was told apart and put in order when the names were strings)
        let mut shut: Vec<(String, Shut)> = Vec::new();
        // (those that this module may not unfold, by the module that declares them)
        let mut barred: std::collections::BTreeMap<String, Vec<(String, NamedItem)>> =
            Default::default();
        let mut with_a_line = Vec::new();
        for &d in met {
            if let Some(row) = self.seen.row_of_kernel(&[KernelRef::Sealed(d)])
                && !self.guard_of(d).iter().all(holds)
            {
                let barred_in = self.shut_in(d, row.name, row.unfoldable);
                let whole = self.def_read(d).map(|def| &**def.name);
                let named = match whole.filter(|_| row.name.contains('.') && barred_in.is_none()) {
                    Some(whole) => self.named_as_said(whole),
                    None => self.named_bare(row.name, whole),
                };
                let name = format!("`{}`", named.spelled());
                match barred_in {
                    // (a named block keeps it, so no line can name it)
                    None if row.name.contains('.') && self.seen.is_written_nowhere_here(d) => {
                        could_unfold.push(d);
                    }
                    Some(_) if let Some(line) = self.opens_with_its_line(cx, d) => {
                        with_a_line.push((named, line));
                    }
                    Some(module) => {
                        let list = barred.entry(module).or_default();
                        if !list.iter().any(|(other, _)| *other == name) {
                            list.push((name, named));
                        }
                    }
                    None => {
                        could_unfold.push(d);
                        // (a block unfolds as a whole: whoever reads of one of its functions reads of all)
                        let block = self.block_as_data(d);
                        // (sorted as the words are: two of one name from two blocks are told in the order of what is said of them)
                        let ticked: Vec<String> = (block.iter())
                            .map(|m| format!("`{}`", m.spelled()))
                            .collect();
                        let key = match ticked.split_last() {
                            Some((last, rest)) => format!(
                                "{name} (which belongs to the `mutual` block of {} and {last}: to name one of them on an `unfolding` line unfolds them all)",
                                rest.join(", ")
                            ),
                            None => name,
                        };
                        shut.push((key, Shut { named, block }));
                    }
                }
            }
        }
        shut.sort_by(|one, other| one.0.cmp(&other.0));
        let of_a_module = |(module, mut names): (String, Vec<(String, NamedItem)>)| {
            names.sort_by(|one, other| one.0.cmp(&other.0));
            OfAModule {
                module: NamedItem::made(Some(&module), None, self.module_said(&module), false),
                definitions: names.into_iter().map(|(_, item)| item).collect(),
            }
        };
        // (nobody can mark a definition of a native extension's module)
        let (native, barred): (Vec<_>, Vec<_>) = barred.into_iter().partition(|(module, _)| {
            crate::report::may_be_a_native_operation(&format!("{module}."))
        });
        // (as the words had it: the module's name, and then the operation's as it is shown)
        let operations: Vec<String> = (native.iter())
            .flat_map(|(module, names)| {
                (names.iter()).map(move |(_, item)| format!("{module}.{}", item.spelled()))
            })
            .collect();
        let said = Clause::DoNotUnfold {
            may_be_unfolded: shut.into_iter().map(|(_, one)| one).collect(),
            a_trial_unfolds: (could_unfold.iter().filter_map(|d| self.def_read(*d)))
                .map(|def| self.named_bare(def.name, Some(&**def.name)))
                .collect(),
            in_a_body: self.signature_state.is_some(),
            laws: (!native.is_empty())
                .then(|| crate::report::native_laws(operations.iter().map(String::as_str))),
            native: native.into_iter().map(of_a_module).collect(),
            barred: barred.into_iter().map(of_a_module).collect(),
        };
        let mut said = error::Legend::of(said, Vec::new());
        for (named, line) in with_a_line {
            said = said.then(self.of_an_abbreviation(named, &line));
            for (d, _) in line {
                if !could_unfold.contains(&d) {
                    could_unfold.push(d);
                }
            }
        }
        (said, could_unfold)
    }

    /// If the sealed constant `c` is an `abbrev` with an `unfolding` line, and this module may unfold and can name all that it waits for in `cx`: those definitions, with their whole names.
    /// (As in [`Self::shut_in`], the `use` lines that pass a name on are not looked at.)
    fn opens_with_its_line(&self, cx: &Cx, c: DefId) -> Option<Vec<(DefId, String)>> {
        let holds = |s| cx.k.theory().holds(s);
        self.seen.for_a_refusal_alone(|seen| {
            let may_be_named = |whole: &str| {
                let d = seen.definition_met(whole)?;
                let row = seen.row_of_kernel(&[KernelRef::Sealed(d), KernelRef::Def(d)])?;
                let may = row.unfoldable || at_home(whole, row.name, seen.prefix());
                (may && !seen.is_written_nowhere_here(d)).then(|| (d, whole.to_string()))
            };
            let symbol = |s| Some(seen.def_read(s)?.name.clone());
            let it = seen.def_read(c)?;
            let it = (&**it.name, it.ty);
            unfold::unfolds_with_its_line(self.terms(), it, &holds, &symbol, &may_be_named)
                .filter(|line| !line.is_empty())
        })
    }

    /// What is said of such an `abbrev`, `named`, which waits for `line`. Each definition is told by a whole path, since a shorter name may come by a `use` line that gives no right to unfold it.
    fn of_an_abbreviation(
        &self,
        named: crate::matter::NamedItem,
        line: &[(DefId, String)],
    ) -> error::Legend {
        let mut passed_on_by = None;
        let mut by_a_path = |whole: &str| match self.seen.out_of_reach(whole) {
            Some(antt_text::show::Spelling::Through(path)) => {
                passed_on_by = passed_on_by.take().or(self.seen.passed_on_by(whole));
                self.item_spelled(Some(whole), self.whole_name_said(&path), false)
            }
            _ => self.item_spelled(Some(whole), self.whole_name_said(whole), false),
        };
        let waits_for = line.iter().map(|it| by_a_path(&it.1)).collect();
        let module = |it: String| {
            crate::matter::NamedItem::made(Some(&it), None, self.module_said(&it), false)
        };
        let said = crate::matter::reason::Clause::AbbreviationWithALine {
            named,
            waits_for,
            passed_on_by: passed_on_by.map(module),
            in_a_body: self.signature_state.is_some(),
        };
        error::Legend::of(said, Vec::new())
    }

    /// If this module may not unfold the sealed constant `c`, declared as `declared_as`: the whole name of the module that declares it, as it is.
    /// (A text is held to more, which is not looked at here: each `use` line that passes the name on must say
    /// `unfoldable` too.)
    fn shut_in(&self, c: DefId, declared_as: &str, unfoldable: bool) -> Option<String> {
        let (whole, own_prefix) = (self.def_read(c)?.name, self.seen.prefix());
        // (no module is set while antt's built-in texts are checked, so the question is not asked of them)
        if unfoldable || own_prefix.is_empty() || at_home(whole, declared_as, own_prefix) {
            return None;
        }
        let module = whole.strip_suffix(declared_as)?.trim_end_matches('.');
        Some(module.to_string())
    }

    /// A module's whole name as a sentence about this declaration states it: behind `package.` where something nearer than the libraries is spelled like
    /// its first segment, as an item's whole name is ([`Self::whole_name_said`]).
    fn module_said(&self, module: &str) -> String {
        let module = &*self.seen.by_the_mounts(module);
        let library = module.split('.').next().unwrap_or(module);
        match self.seen.hides_a_library(&self.place(), library) {
            true => crate::names::written_behind_package(module),
            false => crate::names::shown(module).into_owned(),
        }
    }

    /// What to do about a definition (`it`, or `them`) that this module may not unfold.
    fn without_unfolding(it: &str) -> String {
        format!(
            "use a lemma about {it}, or unfold `K`, if the library has a list `pub unfolding K = …` for {it} (this module may not unfold {it} by name: not marked `unfoldable`)"
        )
    }

    /// A hint for an error that wanted the type `ty` in head form and found it stuck: names the definition that `ty` waits
    /// on, by its whole name or, out of reach, as a term states it, if that is one that does not unfold in `cx`, with what to do about it. The text need not
    /// mention that definition: a computation has come to it. Of a definition with holes it says that. Empty otherwise. The error then holds the name as data too
    /// ([`error::Related::Abstract`]).
    pub(crate) fn waits_on(&self, cx: &Cx, st: &mut Reader<'_, '_>, ty: Val) -> error::Legend {
        self.waits_on_as(cx, st, ty, crate::matter::reason::Waits::AType)
    }

    /// [`Self::waits_on`]; `of`: whether `ty` is a type, or a value that was wanted in head form.
    pub(crate) fn waits_on_as(
        &self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        ty: Val,
        of: crate::matter::reason::Waits,
    ) -> error::Legend {
        let Some((d, name)) =
            (self.stuck_on(cx, st, ty)).and_then(|d| Some((d, self.def_read(d)?.name.to_string())))
        else {
            // (`stuck_on` has forced it: a definition with holes stands at its head by its signature)
            let ty = st.head_in_a_share(ty);
            let head = ty.stuck().then(|| st.spine(ty).head);
            return match head.and_then(|it| st.reference(it)) {
                Some((d, _)) => self.holed_among_these(Some(cx), &[], &[d]),
                None => error::Legend::default(),
            };
        };
        let barred = (self.seen.row_of_kernel(&[KernelRef::Sealed(d)]))
            .is_some_and(|row| self.shut_in(d, row.name, row.unfoldable).is_some());
        if barred && let Some(line) = self.opens_with_its_line(cx, d) {
            let said = self.of_an_abbreviation(self.named_as_stated(Some(cx), &name), &line);
            let asked = |(_, definition)| error::Related::Abstract { definition };
            return said.naming(line.into_iter().map(asked).collect());
        }
        let native = barred && crate::report::may_be_a_native_operation(&name);
        use crate::matter::reason::{Clause, Remedy};
        let remedy = match barred {
            true if native => Remedy::Native {
                laws: crate::report::native_laws([name.as_str()]),
            },
            true => Remedy::ALemma,
            false => Remedy::Unfold {
                in_a_body: self.signature_state.is_some(),
            },
        };
        // (A definition to whose module no path leads from this file is stated as a term states it. What is advised for one that this module may unfold is then
        // no line that the file cannot write.)
        use antt_text::show::Spelling;
        let as_a_term_states_it = || (self.said(&name).to_string(), self.said(&name).is_a_mark());
        let ((stated, a_mark), remedy) = match self.seen.out_of_reach(&name) {
            Some(Spelling::OutOfReach(_)) if !barred => {
                (as_a_term_states_it(), Remedy::NoNameToUnfoldItBy)
            }
            Some(Spelling::OutOfReach(_)) => (as_a_term_states_it(), remedy),
            Some(Spelling::Through(path)) => match self.seen.passed_on_by(&name) {
                // (whether that module passes it on as `unfoldable` is not known here)
                Some(module) if !barred => {
                    let by = crate::matter::NamedItem::made(
                        Some(&module),
                        None,
                        self.module_said(&module),
                        false,
                    );
                    (
                        (self.whole_name_said(&path), false),
                        Remedy::IfPassedOn { by },
                    )
                }
                Some(_) => ((self.whole_name_said(&path), false), remedy),
                // (Through a row for its module it is named in that module's own table, so it unfolds as it was declared to. It is stated as a term states it.)
                None => (as_a_term_states_it(), remedy),
            },
            _ => ((self.whole_name_said(&name), false), remedy),
        };
        // A hint that MAY bear. That the type is stuck is known; that the cure is to make it compute is not: the text that is checked against it may
        // be what is wrong, as a constructor written where an argument too many shifts the others. So the hint does not lead the refusal's lines: the refusal's own sentence,
        // which has the type, does, or its advice where it has some. Where a trial run with nothing but this definition added to the line is refused no more, the hint is
        // borne out, and leads ([`crate::message::Message::a_trial_bore_the_hint_out`]). Where no trial is run (a signature, a `data` or `record` declaration, a `mutual` block), it
        // never leads. One finding does not print it, and leads its own advice with the line: `match-no-step-solves-the-equation`. (It is taken out again only where it is about a native operation and the note under the refusal says the same.)
        let what = match of {
            crate::matter::reason::Waits::AType => "type",
            crate::matter::reason::Waits::AValue => "value",
        };
        let said = Clause::WaitsOn {
            of,
            definition: self.item_spelled(Some(&name), stated, a_mark),
            remedy,
            a_trial_unfolds_it: !barred,
        };
        // (the name as data too: what the refusal asked for)
        let asked = vec![error::Related::Abstract {
            definition: name.clone(),
        }];
        error::Legend::of_checked(said, asked, || {
            self.waits_on_in_words(name.clone(), barred, native, what)
        })
    }

    /// The words of [`Self::waits_on`] as they were made before it was converted (`Legend::of_checked`).
    fn waits_on_in_words(
        &self,
        name: String,
        barred: bool,
        native: bool,
        what: &str,
    ) -> error::Legend {
        let remedy = match barred {
            true if native => {
                format!(": {}", crate::report::native_operations([name.as_str()]))
            }
            true => format!(": {}", Self::without_unfolding("it")),
            false => format!(": {}", self.to_unfold("it")),
        };
        // (A definition to whose module no path leads from this file is stated as a term states it. What is advised for one that this module may unfold is then
        // no line that the file cannot write.)
        use antt_text::show::Spelling;
        let (stated, remedy) = match self.seen.out_of_reach(&name) {
            Some(Spelling::OutOfReach(_)) if !barred => (
                self.said(&name).to_string(),
                ": antt found no name for this file to unfold it by (no path leads from here to its module; antt can miss a module that passes it on, if this file does not import that module); use a lemma about it".to_string(),
            ),
            Some(Spelling::OutOfReach(_)) => (self.said(&name).to_string(), remedy),
            Some(Spelling::Through(path)) => match self.seen.passed_on_by(&name) {
                // (whether that module passes it on as `unfoldable` is not known here)
                Some(module) if !barred => {
                    let remedy = format!(
                        ": it can be unfolded by that name only if `{}` passes it on by a line marked `unfoldable pub`; else use a lemma about it",
                        self.module_said(&module)
                    );
                    (self.whole_name_said(&path), remedy)
                }
                Some(_) => (self.whole_name_said(&path), remedy),
                // (Through a row for its module it is named in that module's own table, so it unfolds as it was declared to. It is stated as a term states it.)
                None => (self.said(&name).to_string(), remedy),
            },
            _ => (self.whole_name_said(&name), remedy),
        };
        let words = format!(
            " — to compute this {what} further antt would have to unfold `{stated}`, which does not unfold here{remedy}"
        );
        // A hint that MAY bear. That the type is stuck is known; that the cure is to make it compute is not: the text that is checked against it may
        // be what is wrong, as a constructor written where an argument too many shifts the others. So the hint does not lead the refusal's lines: the refusal's own sentence,
        // which has the type, does, or its advice where it has some. Where a trial run with nothing but this definition added to the line is refused no more, the hint is
        // borne out, and leads ([`crate::message::Message::a_trial_bore_the_hint_out`]). Where no trial is run (a signature, a `data` or `record` declaration, a `mutual` block), it
        // never leads.
        let may = Box::new(crate::message::MayDo {
            hint: words,
            unfolds: match barred {
                true => Vec::new(),
                false => vec![name.clone()],
            },
            // (taken out again only where it is about a native operation and the note under the refusal says the same)
            on_unfolding: native,
            on_natives: false,
        });
        // (the name as data too: what the refusal asked for)
        let words = crate::message::Part::MayDo(may);
        error::Legend::new(
            crate::matter::Outstanding::HintInPlaceOfAReason,
            words,
            vec![error::Related::Abstract { definition: name }],
        )
    }

    /// What `v` in `cx` is stuck on; for the constant of an `unfold … in`, which no line can name, the first definition that it waits for. No other definition is read.
    fn stuck_on(&self, cx: &Cx, st: &mut Reader<'_, '_>, v: Val) -> Option<DefId> {
        self.stuck_at(cx.k.theory(), st, v)
    }

    /// [`Self::stuck_on`] where `ev` stands.
    fn stuck_at(&self, at: &Theory, st: &mut Reader<'_, '_>, v: Val) -> Option<DefId> {
        let v = st.solved(v);
        let v = at.put_all(st, v);
        let d = st.in_a_share(|st| st.stuck_on(self.metas.natives(), v))??;
        let behind = || self.seen.definition_met(self.a_form(at, d)?.1.first()?);
        Some(behind().unwrap_or(d))
    }

    /// What to do about a definition (`it`, or `them`) that does not unfold where this declaration needs it. What to write comes first and the
    /// reason after it in brackets, since readers cut long lines.
    fn to_unfold(&self, it: &str) -> String {
        match self.signature_state {
            // (a function's body)
            Some(_) => format!(
                "if the body needs {it}, name {it} on an `unfolding` line under this declaration's signature (in a `mutual` block: first inside the block; a definition unfolds by itself only if it is marked `abbrev` and unfolds nothing itself; a line can name it in its own module and those below it, and everywhere if it is marked `unfoldable`)"
            ),
            None => format!(
                "in a definition's signature, write `unfold … in` with {it} named around the part that has to compute, in brackets (if that leaves a blank open, as on the left of `≡`, around the whole equation); or mark `abbrev` what the type has to compute with; or define the type you need in a separate definition that has an `unfolding` line, and use its name (a signature, a `data` or a `record` declaration is read with nothing unfolded, whatever the `unfolding` line under it says; a definition unfolds by itself only if it is marked `abbrev` and unfolds nothing itself)"
            ),
        }
    }

    /// If `d` is a stuck constant that an `unfold … in` stands for (`x.@unfold-1`: [`unfold`]), of this declaration or of another: its whole name, and those of the definitions that must unfold
    /// for it to compute in the branch `at`.
    fn a_form(&self, at: &Theory, d: DefId) -> Option<(String, Vec<String>)> {
        let (name, ty) = self.a_forms_type(d)?;
        let holds = |s| at.holds(s);
        let symbol = |s| Some(self.def_read(s)?.name.clone());
        Some((name, unfold::waits_for(self.terms(), ty, &holds, &symbol)))
            .filter(|(_, waits_for)| !waits_for.is_empty())
    }

    /// [`ShownMetas::form`] of `t`, a term of `cx` as it is printed.
    fn form_shown(
        &self,
        cx: &Cx,
        written: &WrittenHere,
        t: TmId,
    ) -> Option<Box<crate::matter::reason::Clause>> {
        let (ts, mut found) = (self.terms(), None);
        ts.for_each_reachable(&[t], |_, node| {
            if let (Tm::Def(d, _), None) = (node, &found) {
                found = self.a_form(cx.k.theory(), d);
            }
        });
        let by_a_let = || (written.forms.get()?).one_named_in(ts, (cx.k.lvl().0, t));
        let said = match found {
            Some(form) => self.of_a_form(Some(cx), None, form),
            None => by_a_let().and_then(|(name, d)| {
                let form = self.a_form(cx.k.theory(), d)?;
                Some(self.of_a_form(Some(cx), Some(name), form))
            })?,
        };
        Some(Box::new(said))
    }

    /// What is said of [`Self::a_form`]'s constant, which is shown by its name or by the `let` `by`.
    fn of_a_form(
        &self,
        cx: Option<&Cx>,
        by: Option<Name>,
        (whole, waits_for): (String, Vec<String>),
    ) -> crate::matter::reason::Clause {
        crate::matter::reason::Clause::ConstantOfAForm {
            named: match by {
                Some(name) => self.named_bare(&self.terms().name_str(name), None),
                None => self.named_bare(self.seen.short(&whole), Some(&whole)),
            },
            by_a_let: by.is_some(),
            waits_for: (waits_for.iter())
                .map(|it| self.named_as_stated(cx, it))
                .collect(),
        }
    }

    /// Adds [`Self::of_a_form`]'s clause to a refusal in `cx`, if its terms show such a constant and it does not say so yet, and asks for what the constant waits for.
    #[cold]
    #[inline(never)]
    pub(crate) fn say_what_a_form_waits_for(&self, cx: &Cx, refusal: &mut ElabError) {
        self.say_so_by(&unfold::HeldByLets::at(cx, self), Some(cx), refusal);
    }

    /// [`Self::say_what_a_form_waits_for`] at the place that `lets` is of, whose context may be gone.
    fn say_so_by(&self, lets: &unfold::HeldByLets, cx: Option<&Cx>, refusal: &mut ElabError) {
        use antt_text::show::{Item, Node, Syntax, variables_shown};
        let terms = (refusal.message.found().iter()).filter_map(|part| match part {
            Part::Term(term) | Part::Clipped(term, _) => Some(term),
            _ => None,
        });
        let constant = |node: &Node| match node {
            Node::Def(Item::Known(it), _) if antt_text::names::names_a_form(&it.name) => {
                let mut own = self.unfolds.iter().flat_map(|lifts| &lifts.plans);
                let own = own
                    .find(|plan| *plan.name == *it.name)
                    .map(|plan| plan.entry);
                Some((None, own.or_else(|| self.seen.definition_met(&it.name))?))
            }
            _ => None,
        };
        let by_a_let = |term| {
            let shown = variables_shown(Syntax::Surface, term);
            lets.one_by(&|name, _| shown.iter().any(|it| **it == *self.terms().name_str(name)))
        };
        let found = (terms
            .clone()
            .find_map(|term| term.nodes().find_map(constant)))
        .or_else(|| (terms.clone().find_map(|term| by_a_let(term))).map(|(x, d)| (Some(x), d)));
        let Some((by, form)) = found.and_then(|(by, d)| Some((by, self.a_form(lets.branch(), d)?)))
        else {
            return;
        };
        let asked =
            (form.1.iter().cloned()).map(|definition| error::Related::Abstract { definition });
        let asked: Vec<_> = asked.filter(|it| !refusal.related.contains(it)).collect();
        refusal.related.extend(asked);
        let said = vec![self.of_a_form(cx, by, form)];
        let words =
            crate::message::antt_syntax::parts(crate::matter::reason::in_words(&said).as_slice());
        if !(refusal.message.finding()).contains(words.trim_start_matches(" — ")) {
            let said = crate::matter::reason::Reason(said);
            let added = crate::matter::Added::WhatTheTextCannotName { said };
            (refusal.message).adding(|| Some(added.clone()), |message| added.apply(message));
        }
    }

    /// The proposition symbols in the `ψ` of the sealed constant `c`'s type `A [ψ ↦ u]`, in the order written: where all
    /// of them are assumed, a mention of `c` is its body. Of a symbol, itself.
    pub(crate) fn guard_of(&self, c: DefId) -> Vec<DefId> {
        if (self.def_read(c)).is_some_and(|it| self.terms().get(it.ty) == Tm::CofType) {
            return vec![c];
        }
        let (ts, mut out, mut work) = (self.terms(), Vec::new(), vec![self.seal(c).1]);
        while let Some(phi) = work.pop() {
            match ts.get(phi) {
                Tm::CofAnd(a, b) => work.extend([b, a]),
                Tm::CofSym(d) => out.push(d),
                Tm::CofTop => {}
                other => unreachable!("a seal's face is a conjunction of symbols, not {other:?}"),
            }
        }
        out
    }

    /// For each of `symbols`, the first definition that the text named to have it assumed, each once. It is spelled as the text spelled it, since another
    /// way to the same definition may not have the right to unfold it; under an `as` name, or in another front end's text, as a sentence states it.
    fn named_for(&self, symbols: impl Iterator<Item = DefId>) -> Vec<String> {
        let (mut names, mut told) = (Vec::new(), crate::hash::TextSet::default());
        let first = (self.named_to_unfold.iter().rev()).map(|(its, named, at)| (*its, (named, at)));
        let first: Map<_, _> = first.collect();
        for symbol in symbols {
            let Some((definition, at)) =
                (first.get(&symbol)).and_then(|(named, at)| Some((self.def_read(**named)?, **at)))
            else {
                continue;
            };
            let own = definition.name.rsplit('.').next();
            let name = match self.written_at(at) {
                text if !self.toks.minted && text.rsplit('.').next() == own => text.to_string(),
                _ => self.said(definition.name).to_string(),
            };
            if told.insert(name.clone()) {
                names.push(name);
            }
        }
        names
    }
}

/// [`Postponed::goals`]
type GoalsNoted = std::collections::BTreeMap<(u32, u32), (Cx, Val)>;

/// What is noted for hovers, goals and refusals, shared by all the contexts that come of one root by binding and assuming.
#[derive(Default)]
pub struct Postponed {
    /// The kernel context of each hover's type that is printed again when the declaration ends ([`Elab::fill_in_hover_types`]), by its number in
    /// [`Elab::printed_early`].
    pub(crate) hovers: std::cell::RefCell<Map<u32, KCxt>>,
    /// what each `let`'s definition has been read to ([`meta::Reading`]), for all the places of the declaration
    pub(crate) readings: meta::Readings,
    /// The terms that were checked against a type of which a host wants a part, by their places: the context and the type of the last check ([`Elab::note_the_goal`]).
    pub(crate) goals: std::cell::RefCell<GoalsNoted>,
    /// the types that were recorded and are to be shown computed too, the last for each entry; and each entry's index in that list
    #[allow(clippy::type_complexity)]
    pub(crate) hovers_to_compute:
        std::cell::RefCell<(Vec<(Entered, Cx, Val)>, Map<Entered, usize>)>,
    /// Of each of [`Elab::nf_jobs`], by its number: the kernel context in which its [`NfSpec::types`] are read when the task ends, and which of its [`NfSpec::opened`] are `let`s.
    /// (Which jobs a goal has goes by the width of its prints.)
    pub(crate) of_jobs: std::cell::RefCell<Map<usize, (KCxt, Vec<u32>)>>,
}

/// A goal left by a hole (spec §7.2): the report's own record, built here.
pub use crate::report::Goal;
use crate::report::{Entry, EntryKind, Face, Note, NoteKind, Shown};

/// A face of what a hole is to extend.
#[derive(Clone, Copy)]
pub struct PFace {
    /// with no face put in
    pub cof: Val,
    pub val: Val,
    pub is: FaceIs,
    /// of a path constructor's case, the call that it is
    pub call: Option<Val>,
}

#[derive(Clone, Copy)]
pub enum FaceIs {
    Itself,
    /// of the subtype, whose base is shown
    OfASubtype,
    Partial,
}

/// The goal whose record is filled in when the declaration ends: the number of the goal's job, and the record's names.
type AtTheEnd<'a> = (usize, &'a ContextNames);

/// [`type_at_sight_of`] of the variables of `k` that `terms`, over `depth` of them, name, if the terms have fields at all.
fn types_at_sight(k: &KCxt, st: &Reader<'_, '_>, terms: &[TmId], depth: u32) -> TypesAtSight {
    let (ts, mut fields, mut named) = (st.ts, false, Set::<u32>::default());
    ts.for_each_reachable(terms, |_, node| {
        fields |= matches!(node, Tm::Proj(..) | Tm::Rec(_));
    });
    for t in terms.iter().filter(|_| fields) {
        derived::free_levels(ts, *t, depth, &mut |l| _ = named.insert(l));
    }
    let told = |l| Some((l as usize, Some(type_at_sight_of(k, st, l)?)));
    named.into_sorted().filter_map(told).collect()
}

/// The [`type_at_sight`] of the variable of `k` at `level`.
fn type_at_sight_of(
    k: &KCxt,
    st: &Reader<'_, '_>,
    level: u32,
) -> Option<antt_text::copy::TypeHead> {
    let ty = (k.lookup(st, k.lvl().0.checked_sub(1 + level)?))?.ty;
    let shown = type_at_sight(st, ty)?;
    let over = antt_text::copy::NOTHING_KNOWN;
    Some(antt_text::copy::TypeHead::Whole(shown, over))
}

/// A term for as much of the type `ty` as can be read off its value with nothing computed and no step counted. An argument or a domain that is no type, call or constructor stands as
/// `Tm::Prf`, and the free variables of the term mean nothing. For a print, which finds the record of a field by it.
fn type_at_sight(st: &Reader<'_, '_>, ty: Val) -> Option<TmId> {
    use antt_values::{Node, Tm as Text};
    use std::cell::Cell;
    /// (a former's levels are not looked at; a definition that may have some gets one, so that two uses of it are not taken for one)
    fn reference(st: &Reader<'_, '_>, node: Node<'_>) -> Option<Tm> {
        let (ts, id) = (st.ts, |it| st.m.outer_id(it).1);
        let levels = |n| ts.level_args(&vec![ts.level(KLevel::constant(0)); n]);
        Some(match node {
            Node::Record(r, _) => Tm::RecordTy(RecordId(id(r.0)), levels(0)),
            Node::Data(d, sort, _) => Tm::DataTy(
                SortRef {
                    data: DataId(id(d.0)),
                    sort,
                },
                levels(0),
            ),
            Node::Def(d, ls) => Tm::Def(st.def(d), levels(st.m.terms.levels(ls).len().min(1))),
            _ => return None,
        })
    }
    /// A text under `bound` binders of the closure `of`: a variable from further out is what it stands for.
    fn text(st: &Reader<'_, '_>, (t, bound): (Text, u32), of: Val, room: &Cell<u32>) -> TmId {
        let (ts, name) = (st.ts, |it| st.ts.name(&st.m.text_of(it)));
        let part = |t, more| text(st, (t, bound + more), of, room);
        let Some(left) = room.get().checked_sub(1) else {
            return ts.add(Tm::Prf);
        };
        room.set(left);
        ts.add(match st.m.node(t) {
            Node::Var(i) if i >= bound => {
                let entry = st.m.at_index(st.m.scope_of(of), i - bound);
                match value(st, entry, room) {
                    Some(it) => return crate::elab::termmap::shifted(ts, it, 0, bound),
                    None => Tm::Var(antt_terms::syntax::Ix(i)),
                }
            }
            Node::Var(i) => Tm::Var(antt_terms::syntax::Ix(i)),
            Node::Pi(a, b) => Tm::Pi(name(st.m.terms.binder(t)), part(a, 0), part(b, 1)),
            Node::RecTy(labels, types) => {
                let all = st.m.terms.labels(labels).iter().zip(types).zip(0..);
                Tm::RecTy(ts.fields(&Vec::from_iter(
                    all.map(|((&x, &ty), k)| (name(x), part(ty, k))),
                )))
            }
            Node::Ext(n, family, _) => {
                let body = Tm::ExtBody(part(family, n), ts.add(Tm::Sys(ts.args(&[]))));
                return (0..n).fold(ts.add(body), |b, _| ts.add(Tm::Ext(ts.name("_"), b)));
            }
            Node::App(f, args) => {
                return (args.iter()).fold(part(f, 0), |f, &u| ts.add(Tm::App(f, part(u, 0))));
            }
            Node::Proj(of, label) => Tm::Proj(part(of, 0), name(label)),
            Node::Sub(a, ..) | Node::The(_, a) => return part(a, 0),
            node => reference(st, node).unwrap_or(Tm::Prf),
        })
    }
    fn value(st: &Reader<'_, '_>, ty: Val, room: &Cell<u32>) -> Option<TmId> {
        room.set(room.get().checked_sub(1)?);
        let (ts, ty) = (st.ts, st.peek(ty));
        let part = |v| value(st, v, room).unwrap_or_else(|| ts.add(Tm::Prf));
        let (head, arguments) = match st.m.view(ty) {
            Form::Pi(..) | Form::RecTy(..) | Form::Ext(..) => {
                return Some(text(st, (st.m.text_in(ty), 0), ty, room));
            }
            Form::Sub(a, ..) => return Some(part(a)),
            Form::Con(c, fields) => {
                let fields = Vec::from_iter(fields.iter().map(part));
                return Some(ts.add(Tm::Con(st.con(c), ts.args(&fields))));
            }
            Form::Record(r, lv, args) => (Node::Record(r, lv.levels()), args),
            Form::Data(d, sort, lv, args) => (Node::Data(d, sort, lv.levels()), args),
            Form::Call(d, lv, args) | Form::Rigid(d, lv, args) => (Node::Def(d, lv.levels()), args),
            _ => return None,
        };
        let head = ts.add(reference(st, head)?);
        Some(
            arguments
                .iter()
                .fold(head, |f, u| ts.add(Tm::App(f, part(u)))),
        )
    }
    value(st, ty, &Cell::new(64))
}

/// What stands at the head of a type, as a context holds it: a declared record, or a definition at arguments.
pub(crate) fn record_of_a_type(st: &Reader<'_, '_>, ty: Val) -> Option<antt_text::copy::TypeHead> {
    use antt_text::copy::TypeHead;
    match st.m.view(st.peek(ty)) {
        Form::Record(r, ..) => Some(TypeHead::Record(RecordId(st.m.outer_id(r.0).1))),
        Form::Call(d, _, args) | Form::Rigid(d, _, args) => {
            Some(TypeHead::Definition(st.def(d), args.len()))
        }
        _ => None,
    }
}

/// The metavariable that is the type `ty`, as a context holds it, with how many arguments it stands at: `λ C.` checked against `?B → ℕ` binds `C` at such a type.
/// `None` too if something else than an argument is applied to it.
fn the_metavariable_that_is_a_type(
    st: &Reader<'_, '_>,
    ty: Val,
) -> Option<(antt_terms::syntax::MetaId, usize)> {
    let (mut head, mut given) = (st.peek(ty), 0);
    while let Form::App(f, args) = st.m.view(head) {
        (head, given) = (f, given + args.len());
    }
    match st.m.view(head) {
        Form::Var(level) => Some((st.meta_at(level)?, given)),
        _ => None,
    }
}

/// [`record_of_a_type`]; and of a type that was a metavariable when its entry was made, and is solved by now: what stands at the head of the solution.
/// The solution is a term, a λ for each of the metavariable's arguments, so nothing is computed here either. But of such a type the answer hangs on WHEN it is
/// asked. Names that are kept live therefore ask again ([`LiveNames::sync`]).
pub(crate) fn record_of_a_type_by_now(
    st: &Reader<'_, '_>,
    metas: &meta::MetaCxt,
    terms: &Terms,
    ty: Val,
) -> Option<antt_text::copy::TypeHead> {
    let Some((mut m, mut given)) = the_metavariable_that_is_a_type(st, ty) else {
        return record_of_a_type(st, ty);
    };
    // (a solution can be another metavariable at arguments: a few of those are followed)
    for _ in 0..8 {
        let mut body = metas.entry(m).solution()?;
        for _ in 0..given {
            body = match terms.get(body) {
                Tm::Lam(_, under) | Tm::ILam(_, under) | Tm::CLam(_, under) => under,
                Tm::LamP(_, under) => under,
                _ => return None,
            };
        }
        let (mut head, mut applied) = (body, 0);
        while let Tm::App(f, _) = terms.get(head) {
            (head, applied) = (f, applied + 1);
        }
        match terms.get(head) {
            Tm::Meta(next) => (m, given) = (next, applied),
            _ => return antt_text::copy::record_head(terms, body),
        }
    }
    None
}

/// A field of a record value: its label, its type at the value, and its position.
type FieldAt = (Name, Val, usize);

/// An `open` line of a `where` block.
struct OpenedInAClause {
    /// the clause whose block it stands in, with the block
    clause: Span,
    /// what it opens, how many binders that stands beneath, and its type
    value: (TmId, u32, Val),
    /// each name, with the labels that lead from the value to its field
    names: Vec<(TokIx, Vec<String>)>,
}

/// What [`Elab::parts_wanted`] gives.
type PartsWanted = (std::sync::Arc<str>, Vec<(usize, Val)>);

/// What it takes to print the type of an [`Info`] again when its declaration ends: with what has been solved since, and read back ([`Elab::fill_in_hover_types`]).
struct PrintedEarly<'a> {
    /// which of [`Elab::info`], and its span
    info: usize,
    span: Span,
    /// the type as it was printed: a term over `depth` binders
    ty: TmId,
    /// the values that `ty` was read back from ([`Elab::read_back_the_arrows`]), if the text showed a metavariable
    from: Vec<Val>,
    depth: u32,
    /// whether the text showed a metavariable. (Types that are to be read back are kept without. In a build with debug assertions some types that showed none are
    /// kept too: they are printed again as they are, only to hold the second printing to the first, which stays.)
    open: bool,
    /// the binders in scope there
    reach: Reach,
    /// the level below which `let`s were named, and how many moves their table had made ([`meta::LiveLets::moves`])
    lets: (u32, usize),
    /// [`types_at_sight`] of `ty`
    at_sight: TypesAtSight,
    /// for [`Elab::as_a_hover_writes`], if the hover showed a metavariable
    place: Option<WrittenAt>,
    /// if the type may be read back ([`read_again`])
    to_read: Option<read_again::AtAHover<'a>>,
    /// [`AmbientShared::opened_in_a_guest`]
    opened: Option<std::sync::Arc<[crate::scope::OpenedHere]>>,
}

/// What [`Elab::compute_sides_later_over`] wants for the two sides of a comparison that waited and failed.
struct Later {
    deeper: (Vec<LevelKind>, unfold::HeldByLets),
    quoted: [String; 2],
    printed: Few<(TmId, ContextNames)>,
    values: [Val; 2],
    /// [`Reach::guest`]
    guest: Option<(u32, u32)>,
}

/// The unsolved metavariables and level metavariables a printed term or type can show, in the
/// order it shows them (each kind apart; those that only the printed form brings in, and holes
/// shown through hidden entries, come last), and the written `_` whose solved values are part of
/// what it shows, for a message's legend ([`Elab::whose`]). [`ShownMetas::note_as_recorded`]
/// also lists a level metavariable solved to a compound level: a text printed as recorded shows it.
#[derive(Clone, Default, Debug)]
pub struct ShownMetas {
    pub terms: Vec<antt_terms::syntax::MetaId>,
    pub levels: Vec<LevelParam>,
    /// written placeholders (`_`) that a comparison solved and whose values are part of what is
    /// shown (and those their solutions name): the reader sees a value they did not write
    pub decided: Vec<antt_terms::syntax::MetaId>,
    /// the name a listed hole is shown under, when it is not `?N` by its number: a named hole
    /// (`?foo`) shown through a hidden entry that stands for it
    pub shown_as: Few<(antt_terms::syntax::MetaId, std::rc::Rc<str>)>,
    /// the names under which the text shows induction hypotheses that no pattern has named (a
    /// boundary refusal says what such a name is: the user never wrote it)
    pub unnamed_hyps: FewNames,
    /// for each text printed under a message's cap, its term and the names that the print gave
    /// the context's variables: [`Elab::compute_sides_later`] starts from these, so that no term is
    /// read back twice
    pub printed: Few<(TmId, ContextNames)>,
    /// the variables of the context that the printed terms show and that the source cannot name where the message stands, in the
    /// order in which they are shown ([`ContextNames::not_in_scope_in`])
    pub not_in_scope: Few<NotInScope>,
    /// The names that the print gave the context's variables, under a cap or not. What the same message prints later goes by these, so that one name is one variable throughout it.
    pub names: Option<Rc<ContextNames>>,
    /// what is said of the first constant of an `unfold … in` that the printed terms show, by its name or by a `let` that holds it
    pub form: Option<Box<crate::matter::reason::Clause>>,
}

/// What [`Elab::shown_together_with`] gives: the two sides, each with what it shows; and of each further value its term and its print, or `None` where antt
/// does not write it out.
pub(crate) type ShownWith = ([(Part, ShownMetas); 2], Vec<Option<(TmId, Part)>>);

impl ShownMetas {
    pub fn is_empty(&self) -> bool {
        self.terms.is_empty() && self.levels.is_empty() && self.decided.is_empty()
    }

    /// Appends the unsolved level metavariables that `l` shows once solved ones are substituted
    /// and that are not already listed, in the order the level prints them.
    pub fn note_level(&mut self, metas: &meta::MetaCxt, l: &antt_terms::level::Level) {
        for &(p, _) in metas.zonk_level(l).summands().1 {
            if metas.is_level_meta(p)
                && metas.level_solution(p).is_none()
                && !self.levels.contains(&p)
            {
                self.levels.push(p);
            }
        }
    }

    /// The name a message shows `m` under: `?` and the number that it is shown by (`?3`; `numbers`: [`meta::MetaCxt::numbers`]), or for a named hole shown
    /// through a hidden entry, that name (`?foo`).
    pub fn name_of(
        &self,
        numbers: &antt_text::print::MetaNumbers,
        m: antt_terms::syntax::MetaId,
    ) -> String {
        (self.shown_as.iter())
            .find(|(x, _)| *x == m)
            .map_or_else(|| numbers.shown(m.0), |(_, n)| n.to_string())
    }

    /// Puts `first`, the variables that something printed before these terms shows and that the source cannot name, before those of these terms. One that both show is listed
    /// once, if both were printed in one context.
    pub(crate) fn after_what_no_text_names(&mut self, first: Few<NotInScope>) {
        let later = std::mem::replace(&mut self.not_in_scope, first);
        self.not_in_scope.extend(later);
    }

    /// For a refusal that says in its own words what [`Self::unnamed_hyps`] are: the clause on variables leaves them out.
    pub(crate) fn tells_of_its_hypotheses_apart(&mut self) {
        let rest: Vec<NotInScope> = (self.not_in_scope.iter())
            .filter(|one| !self.unnamed_hyps.contains(&one.name))
            .cloned()
            .collect();
        self.not_in_scope = rest.into();
    }

    /// Adds those of `more` that are not yet told of by their names: what only a later print of the message shows is told of with what the sides show, each once.
    fn and_not_in_scope(&mut self, more: &[NotInScope]) {
        let told = |v: &&NotInScope| !self.not_in_scope.iter().any(|w| w.name == v.name);
        let more: Vec<NotInScope> = more.iter().filter(told).cloned().collect();
        self.not_in_scope.extend(more.into());
    }

    /// Appends each metavariable of `more` not already listed, in `more`'s order.
    pub fn extend(&mut self, more: ShownMetas) {
        for m in more.terms {
            if !self.terms.contains(&m) {
                self.terms.push(m);
            }
        }
        for p in more.levels {
            if !self.levels.contains(&p) {
                self.levels.push(p);
            }
        }
        for m in more.decided {
            if !self.decided.contains(&m) {
                self.decided.push(m);
            }
        }
        for (m, n) in more.shown_as.iter() {
            if !self.shown_as.iter().any(|(x, _)| x == m) {
                self.shown_as.push((*m, n.clone()));
            }
        }
        self.unnamed_hyps.extend(more.unnamed_hyps);
        self.printed.append(more.printed);
        self.not_in_scope.extend(more.not_in_scope);
        // (The two sides of a refusal are printed by one assignment: either's names are both's. Where a third print is added, the first's are kept: the sides come first.)
        self.names = self.names.take().or(more.names);
        self.form = self.form.take().or(more.form);
    }

    /// For a text the printer cut ([`antt_text::print::CUT_MARKER`]): keeps only the metavariables
    /// and level metavariables whose names occur in `printed`, so that a legend explains what the
    /// reader can see. `level_name` gives a level metavariable's printed name.
    pub fn keep_printed(
        &mut self,
        numbers: &antt_text::print::MetaNumbers,
        printed: &str,
        level_name: impl Fn(&LevelParam) -> String,
    ) {
        if !printed.ends_with(antt_text::print::CUT_MARKER) {
            return;
        }
        // (a whole name: `?3` is not found inside `?32`, nor a hole's own name `?a` inside `?ab`,
        // `?a-b` or the printer's `?a'`. A hole's own name may hold any character the lexer allows in a
        // name, so it ends only before a character the lexer does not allow in a name. Two exceptions,
        // `⟩` and `]`: a name may hold them, but the printer writes them with no space after a name
        // (`⟨?a, ?b⟩`, `[φ ↦ ?a]`), so they end it too. The printer puts a space before the cut's
        // marker; a name directly followed by the marker counts as ended all the same, since the
        // marker's first character, `…`, is one a name may hold)
        let ends_name = |rest: &str, by_number: bool| {
            let next = rest.chars().next();
            if by_number {
                // (`?` and a number: only a further digit continues it)
                return !next.is_some_and(|c| c.is_ascii_digit());
            }
            rest.starts_with(antt_text::print::CUT_MARKER)
                || !next.is_some_and(|c| crate::token::is_name_char(c) && !matches!(c, '⟩' | ']'))
        };
        let occurs = |name: &str, by_number: bool| {
            (printed.match_indices(name))
                .any(|(at, _)| ends_name(&printed[at + name.len()..], by_number))
        };
        let shown_as = self.shown_as.clone();
        let name_of = |m: &antt_terms::syntax::MetaId| {
            (shown_as.iter())
                .find(|(x, _)| x == m)
                .map_or_else(|| numbers.shown(m.0), |(_, n)| n.to_string())
        };
        // (a hole's own name, or `?` and a number)
        let by_number = |name: &str| name[1..].bytes().all(|b| b.is_ascii_digit());
        self.terms.retain(|m| {
            let name = name_of(m);
            occurs(&name, by_number(&name))
        });
        self.levels.retain(|p| occurs(&level_name(p), true));
    }

    /// Appends the unsolved metavariables and level metavariables of `t` not already listed, in
    /// `t`'s child order.
    pub fn note(&mut self, metas: &meta::MetaCxt, ts: &Terms, t: TmId) {
        metas.unsolved_in(ts, t, &mut self.terms);
        metas.unsolved_levels_in(ts, t, &mut self.levels);
    }

    /// [`Self::note`] for a term that is printed AS RECORDED, its levels not substituted (a late
    /// failure's values). The level metavariables it lists are those the text shows by their own
    /// name under [`meta::MetaCxt::level_names_as_solved`]: open ones, and any solved to a compound
    /// level. Follow it, once the list is final, by [`Self::note_solutions`].
    pub fn note_as_recorded(&mut self, metas: &meta::MetaCxt, ts: &Terms, t: TmId) {
        metas.unsolved_in(ts, t, &mut self.terms);
        metas.written_levels_in(ts, t, &mut self.levels);
    }

    /// Appends the level metavariables still open in what the listed SOLVED ones were solved to:
    /// the message names them when it says what became of those ([`Elab::level_place`]).
    pub fn note_solutions(&mut self, metas: &meta::MetaCxt) {
        for p in self.levels.clone() {
            if metas.level_solution(p).is_some() {
                self.note_level(metas, &antt_terms::level::Level::param(p, 0));
            }
        }
    }
}

/// The part of [`Elab`]'s state that says WHERE a term stands, beside its context.
#[derive(Clone, Default)]
pub struct Ambient {
    /// the copy of a clause that the text being read stands in; 0: none
    pub(crate) in_the_copy: u32,
    /// the rest, which is larger and changes seldom: shared until written to
    shared: Rc<AmbientShared>,
}

impl std::ops::Deref for Ambient {
    type Target = AmbientShared;
    fn deref(&self) -> &AmbientShared {
        &self.shared
    }
}

/// (A copy is made if some [`Ambient`] kept elsewhere shares that part, whether or not the write changes anything: so a
/// `truncate` that may have nothing to cut is guarded by a look at the length.)
impl std::ops::DerefMut for Ambient {
    fn deref_mut(&mut self) -> &mut AmbientShared {
        Rc::make_mut(&mut self.shared)
    }
}

/// The part of [`Ambient`] that is larger and changes seldom.
#[derive(Clone, Default)]
pub struct AmbientShared {
    /// [`Elab::opened`] in a term that was read for a host, with what is lent to that term alone, or in a block's parameters
    pub(crate) opened_in_a_guest: Option<std::sync::Arc<[crate::scope::OpenedHere]>>,
    /// functions whose name is an ordinary variable while their clauses' bodies are read: [`OpaqueFn`]
    pub opaque_fns: Vec<OpaqueFn>,
}

/// What is read and accumulated to word what the core has found of one declaration. Borrowed pieces are the session's;
/// the rest is this declaration's and is dropped or harvested when it ends.
pub struct Elab<'a> {
    pub src: &'a str,
    pub toks: &'a Tokens,
    /// the declaration group's term arena
    pub ast: &'a Ast,
    /// the other arenas that this elaboration has been in ([`Elab::in_arena`]): those of the members of a `mutual` block. A message that is worded when the block ends finds
    /// in them the node that an origin names ([`Elab::item_to_write`]).
    pub(crate) arenas: Vec<&'a Ast>,
    /// the session's declarations, as this elaboration may ask about them
    pub seen: seen::Seen<'a>,
    /// the declaration's level parameter names, outermost (enclosing modules') first
    pub level_names: Vec<String>,
    /// [`ast::Ast::levels_at_least`] of the declaration
    pub level_bounds: antt_text::copy::LevelBounds,
    /// the `module _` blocks the declaration being elaborated stands in (spec §4.12): their
    /// parameters are the leading entries of every context it is elaborated under, their level
    /// parameters the leading ones of `level_names`; a sibling declared under (a prefix of) them
    /// is met applied to those variables ([`Elab::module_prefix_of`]). Set by the session.
    pub modules: ModulePrefix,
    /// the names that `open` lines brought and that are in force where the declaration stands ([`crate::scope::Scoped::opened`]): a
    /// text about it writes such a field by its name, unless the line was refused. With them, the operators of the blocks around it.
    /// Set by the session.
    pub opened: std::sync::Arc<[crate::scope::OpenedHere]>,
    /// the Π nodes of the declared signature's leading telescope — the only place an implicit
    /// binder `{x : A}` may stand (spec §4.11); filled by [`Elab::skeleton`]
    pub(crate) signature_pis: Set<(usize, TmRef)>,
    /// the source span of each term built, for locating a kernel rejection (the innermost term
    /// the kernel names wins)
    pub spans: Spans,
    /// (whoever changes it then calls [`Elab::goals_changed_from`])
    pub goals: Vec<Goal>,
    /// a copy of `goals` that outlives the task ([`Elab::keep_goals_in`])
    goals_kept: Option<GoalSink>,
    /// for each hole, by its place: the binders in scope
    pub(crate) binders_at_holes: Vec<(Span, Reach)>,
    /// Of each of `nf_jobs` that is a goal's, by its number there: the place, if it lies in a leaf of a match, and what the text writes there once the declaration has been read
    /// ([`Self::as_the_text_writes_at_the_end`]).
    pub(crate) places_of_goals: Map<usize, (Option<WrittenAt>, WrittenHere)>,
    /// the group's own names are taken by the group itself
    pub(crate) stands_by_its_signature: bool,
    of_holes_as_told: meta::OfHoles,
    decided_as_told: Vec<(Span, antt_terms::syntax::MetaId)>,
    /// each metavariable that was pruned, with the one whose scope forced it; none for an intersection
    narrowed_as_told: Vec<(
        antt_terms::syntax::MetaId,
        Option<antt_terms::syntax::MetaId>,
    )>,
    /// one per goal whose type was shown: how to compute its normal form after the task
    pub nf_jobs: Vec<NfJob>,
    /// the two jobs of the last refusal that asked for its sides to be computed, or none ([`Elab::compute_sides_later`]). Where several
    /// refusals are told, what they left here is put back, the later ones' marked
    side_jobs: Vec<NfJob>,
    /// the last few prints of [`Elab::shown`], each with the job that shows it computed: taken up if the declaration's refusal holds that very print
    last_prints: std::cell::RefCell<Vec<(std::sync::Arc<antt_text::show::Term>, NfJob)>>,
    /// a few prints of values, each with the job that unfolds it ([`Elab::keep_for_its_head`])
    prints_for_a_host: std::cell::RefCell<Vec<(std::sync::Weak<antt_text::show::Term>, NfJob)>>,
    /// where a print with no cap of its own stops, while a [`Beginnings`] lives
    beginnings: Rc<std::cell::Cell<Option<usize>>>,
    /// the display names and the `let`s of the last context a hover type was recorded in, kept live
    /// ([`LiveNames`]): the next node's context is almost always a step or two from it
    live_names: Option<(LiveNames<'a>, meta::LiveLets)>,
    /// the same for the terms of messages ([`Cx::by_live_names`]), with what they were made under
    names_of_prints: std::cell::Cell<Option<(seen::Seen<'a>, BroughtHere, LiveNames<'a>)>>,
    /// the type at each resolved use of a name, for the editor
    pub info: Vec<Info>,
    /// those of `info` to be printed again when the declaration ends
    printed_early: Vec<PrintedEarly<'a>>,
    /// how many hovers' types were too large to read back with calls read through; `u32::MAX` once one was dear to compute ([`Self::through_grant`])
    through_lost: std::cell::Cell<u32>,
    /// what [`Self::asking_for_hovers`] has cost so far
    hovers_asked_for: std::cell::Cell<u64>,
    /// the steps that the types read for [`shown_as_variables::Hovered`] have cost so far
    types_read_for_hovers: std::cell::Cell<u64>,
    /// remarks that are not errors, reported with the declaration
    pub notes: Vec<Note>,
    /// [`crate::elab::Spent::solved_late`]
    pub solved_late: Vec<(String, Span, u64)>,
    /// for each row of [`crate::elab::Spent::own_work`], its blank
    pub worked_for: Vec<Option<crate::report::Origin>>,
    /// what is to be said of each term that waits for its type, or did: the session makes notes of those that the report shows
    /// ([`Self::note_the_terms_that_wait`])
    pub waiting: Vec<crate::report::Waits>,
    /// source text passed over because the cofibration it stands under could not hold on SOME
    /// visit — settled against `live`, since under a disjunction a face
    /// dead in one branch is usually live in another, and some text is elaborated more than once
    pub(crate) dead: Vec<DeadText>,
    /// what each case of a call has noted of idle entries
    idle: call_words::Idle,
    /// whether to record `info` at all (the editor wants it; `antt check` does not)
    pub record_info: bool,
    /// whether to record where each projection `.f` and each label of a record term leads ([`Elab::note_projection`], [`Elab::note_label`]): set throughout an editor's analysis of a
    /// declaration. So it holds also in the run that records nothing else, which is made where recording the types met a limit
    /// or an internal check of antt's failed. Noting one prints no type and takes no step
    pub record_projections: bool,
    /// [`Elab::for_a_print`]
    pub(crate) printed: bool,
    /// if `info`'s types are printed whole ([`crate::session::CheckOptions::whole_types`]): their bounds
    pub whole_types: Option<HoverRoom>,
    gathers: Gather,
    pub(crate) filled: Vec<Filled>,
    /// where a refusal at a resource limit reads which of the mode switch's comparisons was being
    /// made when the task stopped ([`Elab::keep_comparison_in`]); `None`: not kept
    comparing: Option<std::rc::Rc<ComparisonSink>>,
    /// what costs steps to say beside a refusal is sought
    pub(crate) seeks: bool,
    pub(crate) named_bare: Option<std::sync::Arc<super::NamedBare>>,
    /// the run is a trial, of which the status and the first refusal are asked
    pub(crate) in_a_trial: bool,
    /// where a refusal at a resource limit reads what the task was deciding when it stopped
    /// ([`Deciding`], [`Elab::keep_question_in`]); `None`: not kept
    deciding: Option<QuestionSink>,
    /// this declaration's metavariables (spec §5): holes' placeholders, `_`, omitted implicit
    /// and level arguments
    pub metas: meta::MetaCxt,
    /// postponed constraints that FAILED when a later solution re-ran them (spec §5.3 "Blocked
    /// constraints"): definite mismatches found after the comparison that postponed them had
    /// returned, reported at the horizon at each constraint's own site
    pub woken_failures: Vec<(meta::ConstraintId, unify::UnifyError)>,
    look_ups: lookup::Kept<'a>,
    /// the `module _` block whose parameters are being read, with its place among those around
    block_in_hand: Option<(usize, crate::scope::ModuleId)>,
    /// `Some`: what is being told stands in a body, and not in a signature
    pub signature_state: Option<crate::report::Signature>,
    /// the group that is being told, or the tactic's call, stands in an `abbrev`
    pub of_an_abbrev: bool,
    /// the group is `unfoldable`
    pub(crate) of_an_unfoldable: bool,
    /// it is an `open` or `use` line
    pub(crate) of_a_line: bool,
    /// the sealed constants that this declaration's text has mentioned ([`Elab::met_sealed`]), for a refusal's note
    /// ([`Elab::shut_here`])
    sealed_met: Vec<DefId>,
    /// the first thing that this run has asked for and that was not admitted ([`Elab::rests_on`])
    not_admitted: NotAdmittedSink,
    /// the proposition symbols that the declaration's body stands under, those of its `unfolding` line ([`Elab::under_symbols`] sets it): empty
    /// while the signature is read
    pub(crate) body_symbols: std::cell::RefCell<LineSymbols>,
    /// what [`Elab::brought_here`] gave last, so that its words are gathered once
    brought_last: std::cell::RefCell<Option<BroughtHere>>,
    /// each proposition symbol that the text has asked for, with the definition that it named for it and the place of that name
    named_to_unfold: Vec<(DefId, DefId, Span)>,
    /// how many lines of their contexts this declaration's goals have found too large to write out at the whole grant ([`Cx::render`])
    lines_too_large: std::cell::Cell<u32>,
    /// The functions of this declaration that stood as variables while their clauses were compiled ([`AmbientShared::opaque_fns`]), and do so no more. A comparison that waited is told at the
    /// declaration's end, in its own context, where such a variable still stands: it is named as the text names it ([`is_a_variable_of`] knows it there).
    pub(crate) were_in_hand: Vec<OpaqueFn>,
    /// [`BodiesRead`] of this declaration's task, as of the last [`Elab::note_reads`]
    bodies_read: BodiesRead,
    /// those of them that the core has read
    read_in_the_run: BodiesRead,
    /// the definitions that head patterns of this declaration: what a clause has matched is shown as their call
    pub(crate) patterns: std::sync::Arc<[written_out::StandsFor]>,
    /// what is left of [`written_out::FOLDING_STEPS`]
    folding_left: std::cell::Cell<u64>,
    /// why the patterns could not be written out
    pub(crate) patterns_unwritten: Option<ElabError>,
    /// the variables that stand for their arguments: each binder, the definition, and the argument's place among all its arguments
    arguments_of_patterns: Vec<(BinderId, DefId, usize)>,
    /// the `where`-bound functions lifted so far (spec §4.12; `lift.rs`), by the token of their
    /// signature's name — what a `Head::Where` denotes in the text that is being read
    pub where_fns: lift::WhereFns,
    /// the `open` lines of the `where` blocks that have been read, for the goals of the holes in their clauses
    opened_in_clauses: Vec<OpenedInAClause>,
    /// what [`Self::helpers_in_view`] has found out
    helpers_bodies: std::cell::RefCell<Map<antt_terms::syntax::MetaId, Option<(u32, TmId)>>>,
    /// what this task keeps of its `unfold … in` forms; `None`: it was opened with no layer, and refuses the form
    pub(crate) unfolds: Option<unfold::Lifts>,
    /// the written names of ALL the `where`-bound functions of the declaration, or of the `mutual` group, however
    /// deep ([`Self::read_where_names`]). An item of the module that is so spelled is printed whole throughout the
    /// declaration (`Copier::hidden_by`): also in a clause that the function does not reach, where nothing hides
    /// the item. So the list is the same whenever a text is printed, or printed again
    pub where_names: std::sync::Arc<[std::sync::Arc<str>]>,
    /// the arenas of those functions' texts
    where_arenas: Vec<&'a crate::ast::Ast>,
    /// the written names of what this elaborator is for: the function, the record, the data type and its constructors, or those of the `mutual`
    /// group. Inside its declaration such a name hides a library of its spelling (a constructor's from its own type
    /// on), though the module has no item of that name until the group is admitted. So throughout the declaration the library's items are printed behind `package.`
    /// (`Copier::knowing_what_hides_a_library`)
    pub declared: std::sync::Arc<[std::sync::Arc<str>]>,
    /// the declaration or group in hand is read as a sketch, for a hole in a `where` block or a sibling's text too
    pub a_hole_in_the_group: bool,
    /// what the rules around the term being elaborated have set for it
    pub amb: Ambient,
    /// the positions of the type of each `elim [ … ]` with no scrutinee whose type has an implicit one, for a refusal's hint
    ahead_of_an_elim: Map<(usize, TmRef), Box<[Option<ImplicitBinder>]>>,
    /// the list entries, each with its arena's number, whose last reading was made a function of some fields of a blank
    pub(crate) leave_fields_open: Set<(u32, crate::ast::TmRef)>,
}

impl<'a> Elab<'a> {
    pub fn new(
        src: &'a str,
        toks: &'a Tokens,
        ast: &'a Ast,
        seen: seen::Seen<'a>,
        level_names: Vec<String>,
    ) -> Elab<'a> {
        let decl_levels = u32::try_from(level_names.len()).expect("level parameter count fits u32");
        Elab {
            src,
            toks,
            ast,
            arenas: Vec::new(),
            seen,
            level_bounds: (ast.levels_at_least(level_names.len())).unwrap_or_default(),
            level_names,
            modules: ModulePrefix::default(),
            opened: std::sync::Arc::new([]),
            signature_pis: Set::default(),
            spans: Spans::default(),
            goals: Vec::new(),
            goals_kept: None,
            binders_at_holes: Vec::new(),
            places_of_goals: Map::default(),
            stands_by_its_signature: false,
            of_holes_as_told: Default::default(),
            decided_as_told: Vec::new(),
            narrowed_as_told: Vec::new(),
            nf_jobs: Vec::new(),
            side_jobs: Vec::new(),
            last_prints: Default::default(),
            prints_for_a_host: Default::default(),
            beginnings: Default::default(),
            live_names: None,
            names_of_prints: Default::default(),
            comparing: None,
            seeks: false,
            named_bare: None,
            in_a_trial: false,
            deciding: None,
            info: Vec::new(),
            printed_early: Vec::new(),
            through_lost: Default::default(),
            hovers_asked_for: Default::default(),
            types_read_for_hovers: Default::default(),
            notes: Vec::new(),
            solved_late: Vec::new(),
            worked_for: Vec::new(),
            waiting: Vec::new(),
            dead: Vec::new(),
            idle: Default::default(),
            record_info: false,
            record_projections: false,
            printed: false,
            whole_types: None,
            gathers: Gather::Nothing,
            filled: Vec::new(),
            amb: Ambient::default(),
            ahead_of_an_elim: Map::default(),
            leave_fields_open: Set::default(),
            metas: meta::MetaCxt::new(decl_levels, seen.stack())
                .numbering_after(seen.holes_of_the_group())
                .with_native_ops(seen.natives())
                .standing_in(ast.tree()),
            woken_failures: Vec::new(),
            look_ups: Default::default(),
            block_in_hand: None,
            signature_state: None,
            of_an_abbrev: false,
            of_an_unfoldable: false,
            of_a_line: false,
            sealed_met: Vec::new(),
            not_admitted: Default::default(),
            body_symbols: Default::default(),
            brought_last: Default::default(),
            named_to_unfold: Vec::new(),
            lines_too_large: Default::default(),
            were_in_hand: Vec::new(),
            bodies_read: Default::default(),
            read_in_the_run: Default::default(),
            patterns: Default::default(),
            folding_left: written_out::FOLDING_STEPS.into(),
            patterns_unwritten: None,
            arguments_of_patterns: Vec::new(),
            where_fns: lift::WhereFns::default(),
            opened_in_clauses: Vec::new(),
            helpers_bodies: Default::default(),
            unfolds: None,
            where_names: std::sync::Arc::new([]),
            where_arenas: Vec::new(),
            declared: std::sync::Arc::new([]),
            a_hole_in_the_group: false,
        }
    }

    pub fn terms(&self) -> &'a Terms {
        self.seen.terms()
    }

    pub fn text(&self, t: TokIx) -> &'a str {
        self.toks.text(self.src, t)
    }

    /// The whole name of what the group declares at `t`.
    pub(crate) fn whole_name_at(&self, t: TokIx) -> String {
        [self.seen.prefix(), self.toks.declared(self.src, t)].concat()
    }

    pub fn name(&self, t: TokIx) -> Name {
        self.terms().name(self.text(t))
    }

    pub fn anon(&self) -> Name {
        self.terms().name("_")
    }

    pub fn span(&self, t: TmRef) -> Span {
        self.ast.span(t)
    }

    /// Whether the group in hand is printed while its types are recorded. An editor shows a binder that
    /// has a written type by that text, which it reads off the concrete syntax. A print is of a tree that has none, so there such a
    /// binder's type is recorded like any other's.
    pub(crate) fn for_a_print(&self) -> bool {
        self.printed
    }

    /// The node `e` as a whole, for a record of its type.
    pub(crate) fn whole(&self, e: TmRef) -> At {
        At {
            span: self.span(e),
            about: About::Node(self.ast.tree(), e),
        }
    }

    /// The name at the head of the node `e`, or a part of it, written at `span`, for a record of its type.
    pub(crate) fn head_of(&self, e: TmRef, span: Span) -> At {
        At {
            span,
            about: About::Head(self.ast.tree(), e),
        }
    }

    /// The name that the token `tok` is, for a record of its type.
    pub(crate) fn name_at(&self, tok: TokIx) -> At {
        At {
            span: self.toks.span(tok),
            about: About::Name(tok),
        }
    }

    /// [`Self::source_of`]; but of a node that stands for a member of a set, which is written in no text, the name that the member
    /// has where it is declared, with its mark. It lists a read of the member's row.
    pub(crate) fn as_written(&self, t: TmRef) -> String {
        self.naming_a_member(t, |row, _| crate::names::shown(row.name).into_owned())
    }

    /// [`Self::as_written`], with a member named as a call whose context is `cx` could write it in the set's place.
    pub(crate) fn as_a_call_writes(&self, cx: &Cx, t: TmRef) -> String {
        self.naming_a_member(t, |row, passes| {
            let Some(whole) = self.whole_name_of(row.kernel) else {
                return crate::names::shown(row.name).into_owned();
            };
            // (two constructors that share a name share their whole name, by which the ways to write it go)
            let shared =
                matches!(row.kernel, KernelRef::Con(c) if self.seen.con_shares_its_name(c));
            let by_a_line = match row.kernel {
                KernelRef::Def(d) | KernelRef::Sealed(d) if !passes.is_empty() => {
                    (self.seen).by_a_line_that_passes(&self.place(), (d, whole), passes)
                }
                _ => None,
            };
            let near = || self.can_write(cx, whole).filter(|_| !shared);
            let said = match by_a_line.as_deref().or_else(near) {
                Some(near) => crate::names::shown(near).into_owned(),
                None => self.said_of(row.kernel, whole).to_string(),
            };
            let said = match !said.contains('.') && self.seen.names_a_part_at(&self.place(), &said)
            {
                true => format!("({said})"),
                false => said,
            };
            if by_a_line.is_some() || !row.module.take(passes) {
                return said;
            }
            let name = |p: antt_terms::level::LevelParam| match self.level_names.get(p.0 as usize) {
                Some(name) => crate::names::written(name).into_owned(),
                None => "_".to_string(),
            };
            // (what the place shares with the item is not written behind a name of this module's)
            let shared = row.module.shared_with(&self.modules).map_or(0, |it| it.0);
            let shared = if near().is_some() { shared as usize } else { 0 };
            let passed = passes.levels().iter().skip(shared);
            let passed = passed.flatten().map(|l| l.show_with(&name));
            let own = row.level_names.len() - passes.levels().len().max(shared);
            if shared == row.level_names.len() {
                return said;
            }
            let levels = passed.chain(std::iter::repeat_n("_".to_string(), own));
            format!(
                "{said} {}",
                crate::names::braces(Vec::from_iter(levels).join(", "))
            )
        })
    }

    fn naming_a_member(
        &self,
        t: TmRef,
        name: impl Fn(seen::Row<'_>, &ast::Passes) -> String,
    ) -> String {
        use crate::ast::{Head, Tm};
        if !self.ast.is_brought(t) {
            return self.source_of(t);
        }
        let (mark, named) = match self.ast.get(t) {
            Tm::Back(e) => (format!("{} ", crate::tactic::BACK_MARK), *e),
            _ => (String::new(), t),
        };
        match self.ast.get(named) {
            Tm::Head(Head::Global(g, passes)) => {
                format!("{mark}{}", name(self.seen.row(*g), passes))
            }
            Tm::Head(Head::Con(one)) if one.len() == 1 => {
                format!("{mark}{}", name(self.seen.row(one[0]), &Default::default()))
            }
            _ => self.source_of(t),
        }
    }

    /// The source text at `at`, for a message that quotes it; "…" for the place of what a host built, which stands in no text.
    pub(crate) fn quoted_at(&self, at: Span) -> &'a str {
        match at.holds_in(self.src) {
            true => at.text(self.src),
            false => "…",
        }
    }

    /// [`Self::source_of`] as a datum of a message: `None` inside for what a host built, which stands in no text.
    pub(crate) fn quoted(&self, t: TmRef) -> crate::matter::Quoted {
        let at = self.span(t);
        // (an empty stretch holds no text either: what a host built at no place of its own)
        let in_a_text = at.holds_in(self.src) && !at.text(self.src).trim().is_empty();
        crate::matter::Quoted::of_the_source(in_a_text.then(|| self.source_of(t)))
    }

    /// The item of the whole name `whole`, if antt knows which is meant, spelled `spelled`: with the module that declares it ([`seen::Seen::module_of`]).
    fn item_spelled(
        &self,
        whole: Option<&str>,
        spelled: String,
        a_mark: bool,
    ) -> crate::matter::NamedItem {
        let module = whole.and_then(|whole| self.seen.module_of(whole));
        crate::matter::NamedItem::made(whole, module, spelled, a_mark)
    }

    /// A kernel item as a datum of a message about a place whose context is `cx`: its whole name, its module, and how a term that is printed there would write it ([`Self::said_in`]).
    pub(crate) fn named_in(&self, cx: &Cx, whole: &str) -> crate::matter::NamedItem {
        let said = self.said_in(cx, whole);
        self.item_spelled(Some(whole), said.to_string(), said.is_a_mark())
    }

    /// A kernel item as a datum of a message, as a sentence about this declaration states it ([`Self::stated`]); `cx`: the refusal's context, where it is at hand.
    fn named_as_stated(&self, cx: Option<&Cx>, whole: &str) -> crate::matter::NamedItem {
        let said = self.stated(cx, whole);
        self.item_spelled(Some(whole), said.to_string(), said.is_a_mark())
    }

    /// A kernel item as a datum of a message, as a sentence about this declaration states it where no context is at hand ([`Self::said`]).
    pub(crate) fn named_as_said(&self, whole: &str) -> crate::matter::NamedItem {
        self.named_as_stated(None, whole)
    }

    /// [`Self::named_as_stated`] of the constructor `c`; behind its data type, if a way leads to that alone.
    pub(crate) fn constructor_named(
        &self,
        cx: Option<&Cx>,
        (c, whole): (antt_terms::syntax::ConRef, &str),
    ) -> crate::matter::NamedItem {
        let said = Some(self.stated(cx, whole)).filter(|said| !said.is_a_mark());
        let said = said.unwrap_or_else(|| self.said_of(KernelRef::Con(c), whole));
        self.item_spelled(Some(whole), said.to_string(), said.is_a_mark())
    }

    /// The author's own text at `at`, on one line, as a datum of a message: `None` inside for what a host built, which stands in no text. ([`Self::quoted`], for whoever has a span and
    /// no node: the compiler of matches.)
    pub(crate) fn quoted_span(&self, at: Span) -> crate::matter::Quoted {
        let in_a_text = at.holds_in(self.src) && !at.text(self.src).trim().is_empty();
        let marks = || self.toks.layout_on_one_line(at);
        let on_one_line = || crate::session::one_line(self.src, &[], &marks(), at);
        crate::matter::Quoted::of_the_source(in_a_text.then(on_one_line))
    }

    /// A variable as a datum of a message, by the name `shown` that the message's terms show it by.
    pub(crate) fn named_as_shown(&self, shown: &str) -> crate::matter::NamedItem {
        crate::matter::NamedItem::made(None, None, shown.to_string(), false)
    }

    /// A piece of the author's text that was kept, on one line and perhaps abridged, when something was made of it: the term that a metavariable stands in for, the words of a
    /// nested action, a numeral's digits, a quoted text.
    pub(crate) fn quoted_as_kept(&self, text: &str) -> crate::matter::Quoted {
        crate::matter::Quoted::of_the_source(Some(text.to_string()))
    }

    /// An item as a datum of a message, named AS THE AUTHOR WROTE IT at `t`; `whole`: its whole name, where antt knows which item is meant.
    pub(crate) fn named_as_written(
        &self,
        t: TmRef,
        whole: Option<&str>,
    ) -> crate::matter::NamedItem {
        self.item_spelled(whole, self.source_of(t), false)
    }

    /// An item as a datum of a message, named BARE, by the last part `bare` of its name, as a sentence names a constructor of a type that it has just named, or a type that is
    /// being declared; `whole`: its whole name, where it has one yet.
    pub(crate) fn named_bare(&self, bare: &str, whole: Option<&str>) -> crate::matter::NamedItem {
        let spelled = crate::names::shown(bare).into_owned();
        self.item_spelled(whole, spelled, false)
    }

    /// [`Self::named_bare`] of an item whose whole name the kernel's table holds: for a list that can be as long as a declaration, once for each error. The text is shared.
    pub(crate) fn named_bare_of(&self, whole: &std::sync::Arc<str>) -> crate::matter::NamedItem {
        let bare = whole.rsplit('.').next().unwrap_or(whole);
        let spelled = crate::names::shown(bare).into_owned();
        let module = self.seen.module_of(whole);
        crate::matter::NamedItem::sharing(Some(whole.clone()), module, spelled, false)
    }

    /// A record's label as a datum of a message ([`crate::names::label`]).
    pub(crate) fn label_named(&self, label: &str) -> crate::matter::NamedItem {
        self.named_so(&crate::names::label(label), None)
    }

    /// The name that the author wrote at the token `tok`, as a datum of a message: a binder's, a label's, or that of the function being defined.
    pub(crate) fn named_at(&self, tok: TokIx) -> crate::matter::NamedItem {
        match self.toks.kind(tok) {
            crate::token::TokKind::Name => self.named_bare(self.text(tok), None),
            _ => self.label_named(self.text(tok)),
        }
    }

    /// [`Self::named_at`] of a label, with its brackets.
    pub(crate) fn named_label(&self, label: ArgLabel) -> crate::matter::NamedItem {
        self.named_at(label.tok).of_an_instance(label.instance)
    }

    /// An implicit binder of a signature as a datum of a message, with its brackets.
    pub(crate) fn named_implicit(&self, binder: &ImplicitBinder) -> crate::matter::NamedItem {
        (self.named_bare(&binder.name, None)).of_an_instance(binder.instance)
    }

    /// [`ImplicitBinder::takes`] of a label of the text in hand.
    pub(crate) fn fits(&self, label: ArgLabel, binder: &ImplicitBinder) -> bool {
        binder.takes(label, self.text(label.tok))
    }

    /// The one of `binders` that would take `label` in the other brackets, if none takes it as it is.
    pub(crate) fn fits_in_other_brackets<'b>(
        &self,
        label: ArgLabel,
        mut binders: impl Iterator<Item = &'b ImplicitBinder> + Clone,
    ) -> Option<&'b ImplicitBinder> {
        let other = ArgLabel {
            instance: !label.instance,
            ..label
        };
        let found = binders.clone().find(|b| self.fits(other, b))?;
        (!binders.any(|b| self.fits(label, b))).then_some(found)
    }

    /// The refusal of `label`, if [`Self::fits_in_other_brackets`] finds a binder. `binds`: the label is a pattern's or a λ's.
    #[cold]
    #[inline(never)]
    pub(crate) fn in_other_brackets<'b>(
        &self,
        label: ArgLabel,
        binders: impl Iterator<Item = &'b ImplicitBinder> + Clone,
        binds: bool,
    ) -> Option<ElabError> {
        let binder = self.named_implicit(self.fits_in_other_brackets(label, binders)?);
        let finding = crate::matter::type_mismatch::Finding::InOtherBrackets { binder, binds };
        Some(ElabError::of(self.toks.span(label.tok), finding))
    }

    /// An item as a datum of a message, named by `written`, which is as a text writes it already, escapes and all (`Elab::constructor_as_written`); `whole`: its whole name, where
    /// antt knows which item is meant.
    pub(crate) fn named_so(&self, written: &str, whole: Option<&str>) -> crate::matter::NamedItem {
        self.item_spelled(whole, written.to_string(), false)
    }

    /// A native extension as a datum of a message, by the name that it gives itself. It is no item of the language: it has no whole name, and the name is written as it is.
    pub(crate) fn named_extension(&self, name: &str) -> crate::matter::NamedItem {
        crate::matter::NamedItem::made(None, None, name.to_string(), false)
    }

    /// The metavariable `m`, which is not determined yet, as a datum of a message; `stands_for`: what it stands for.
    fn open_as(
        &self,
        m: antt_terms::syntax::MetaId,
        stands_for: crate::matter::reason::StandsFor,
    ) -> crate::matter::clauses::Open {
        crate::matter::clauses::Open {
            shown_as: crate::matter::MetaName::shown_as(self.metas.shown(m)),
            stands_for,
            introduced_at: self.metas.entry(m).origin.site(),
        }
    }

    /// The unsolved metavariable `m` as a datum of a message: "?k (whose it is)".
    pub(crate) fn open(&self, m: antt_terms::syntax::MetaId) -> crate::matter::clauses::Open {
        self.open_as(m, self.described_as_data(m))
    }

    /// The metavariable `m` as a datum of a message, described by its own origin ([`meta::Origin::describe`]) and not by what it came from.
    pub(crate) fn open_by_its_own_origin(
        &self,
        m: antt_terms::syntax::MetaId,
    ) -> crate::matter::clauses::Open {
        let of = self.origin_as_data(&self.metas.entry(m).origin);
        self.open_as(m, crate::matter::reason::StandsFor { a_part: false, of })
    }

    /// What [`meta::MetaCxt::first_undetermined_in`] has found, as a datum of a message ([`meta::MetaCxt::undetermined_in`] has the same in words).
    pub(crate) fn first_open_as_data(
        &self,
        open: meta::Undetermined,
    ) -> crate::matter::clauses::FirstOpen {
        use crate::matter::clauses::FirstOpen;
        match open {
            meta::Undetermined::Meta(m) => FirstOpen::Metavariable {
                which: Box::new(self.open_by_its_own_origin(m)),
            },
            meta::Undetermined::Level(p) => {
                let legend = self.level_legend(p);
                FirstOpen::Level {
                    shown_as: crate::matter::MetaName::shown_as(legend.name),
                    stands_for: crate::matter::NotYet::of(
                        crate::matter::Outstanding::WhatAMetavariableStandsFor,
                        legend.whose.into(),
                    ),
                    introduced_at: legend.site,
                }
            }
        }
    }

    /// The edit that decides `open`, for a sentence that has mentioned it.
    pub(crate) fn what_decides(&self, open: meta::Undetermined) -> crate::matter::NotYet {
        match open {
            meta::Undetermined::Meta(m) => crate::matter::NotYet::of(
                crate::matter::Outstanding::WhatDecidesAMetavariable,
                self.decided_by(m, true).into(),
            ),
            meta::Undetermined::Level(p) => self.undetermined_level_as_data(p).1,
        }
    }

    /// The refusal of a call that went without `open`, which was left out outside it, begins by saying what to write, and where. `named`: it has the edit already.
    pub(crate) fn asks_first_for(
        &self,
        (open, named): (meta::Undetermined, bool),
        call: Span,
        refusal: &mut ElabError,
    ) {
        // (the edit is for what the refusal itself names)
        let its = refusal.undetermined().map(meta::Undetermined::Meta);
        let (open, what, related) = match its.filter(|_| named).unwrap_or(open) {
            meta::Undetermined::Meta(m) => {
                let m = self.metas.waits_on(m).first().copied().unwrap_or(m);
                (
                    meta::Undetermined::Meta(m),
                    self.described(m),
                    self.place_of(m),
                )
            }
            meta::Undetermined::Level(p) => {
                let lines = self.toks.lines(self.src);
                (
                    meta::Undetermined::Level(p),
                    self.level_legend(p).whose,
                    self.level_place(&lines, p).1,
                )
            }
        };
        let error::Related::Introduced { at, .. } = &related else {
            return;
        };
        let blank = what.ends_with("`_`");
        if named && (blank || call.covers(*at))
            || matches!(open, meta::Undetermined::Meta(m) if self.metas.is_hole(m))
            || matches!(open, meta::Undetermined::Level(p) if self.metas.level_origin(p).of_the_hole.is_some())
        {
            return;
        }
        let edit = (!named && !blank).then(|| match open {
            meta::Undetermined::Meta(m) => self.undetermined_as_data(m).decided_by,
            meta::Undetermined::Level(_) => self.what_decides(open),
        });
        let what = if what == "`_`" {
            "the `_`".into()
        } else {
            what
        };
        let what = crate::matter::NotYet::of(
            crate::matter::Outstanding::WhatAMetavariableStandsFor,
            what.into(),
        );
        let behind = !named && refusal.kind == ElabErrorKind::RewriteNoOccurrence;
        let added = crate::matter::Added::WhatNoTacticChooses {
            what,
            behind,
            at: self.place_of_the_token(*at),
            edit,
        };
        (refusal.message).adding(|| Some(added.clone()), |message| added.apply(message));
        if !refusal.related.contains(&related) {
            refusal.related.push(related);
        }
    }

    /// The unsolved metavariable `m`, for a message about a type that is `m`, with what decides it: "?1 (the implicit argument {B} of `omap`)" and "give it as `omap {B = …}`". A pruned, split or
    /// refined metavariable is decided where the one it came from is. For a term that waits for its type: what it waits for, and what decides that.
    pub(crate) fn undetermined_as_data(
        &self,
        m: antt_terms::syntax::MetaId,
    ) -> crate::matter::clauses::Undetermined {
        use crate::matter::{NotYet, Outstanding};
        let decided_by = |m, mentioned| {
            let edit = self.decided_by(m, mentioned).into();
            NotYet::of(Outstanding::WhatDecidesAMetavariable, edit)
        };
        let on = self.metas.waits_on(m);
        match on.iter().find(|b| !self.metas.is_hole(**b)).or(on.first()) {
            Some(&b) => crate::matter::clauses::Undetermined {
                which: self.open(m),
                waits_for: Some(self.open(b)),
                decided_by: decided_by(b, true),
            },
            None => crate::matter::clauses::Undetermined {
                which: self.open(m),
                waits_for: None,
                decided_by: decided_by(m, false),
            },
        }
    }

    /// Of the level metavariable `p`, as data of a message: its name as it is shown, and what decides it ([`Self::level_decided_by`]).
    pub(crate) fn undetermined_level_as_data(
        &self,
        p: antt_terms::level::LevelParam,
    ) -> (crate::matter::MetaName, crate::matter::NotYet) {
        use crate::matter::{MetaName, NotYet, Outstanding};
        (
            MetaName::shown_as(self.metas.level_meta_legend(p).name),
            NotYet::of(
                Outstanding::WhatDecidesAMetavariable,
                self.level_decided_by(p),
            ),
        )
    }

    /// The refusal of the finding that `finding` makes around which metavariable `m` is and what decides it. It is about `m`, and carries the place where `m` was introduced.
    pub(crate) fn finds_undetermined<F: Into<crate::matter::Matter>>(
        &self,
        m: antt_terms::syntax::MetaId,
        span: Span,
        finding: impl FnOnce(Box<crate::matter::clauses::Undetermined>) -> F,
    ) -> ElabError {
        let undetermined = Box::new(self.undetermined_as_data(m));
        ElabError::of(span, finding(undetermined))
            .about(m)
            .with_related(vec![self.place_of(m)])
    }

    /// A subterm's own source text as its tokens joined by single spaces (comments and line
    /// breaks gone), with the brackets around its first and last parts and its `do` blocks whole — for quoting what the user
    /// wrote back in a message; for another front end's text, the text itself on one line, its
    /// comments kept.
    pub fn source_of(&self, t: TmRef) -> String {
        use crate::token::TokKind::{LParen, ProjName, ProjNum, RParen};
        let sp = self.ast.with_its_blocks(t);
        // (what a host built stands in no text)
        if !sp.holds_in(self.src) {
            return "…".into();
        }
        let on_one_line = || {
            let text = crate::session::one_line(self.src, &[], &[], sp);
            if text.is_empty() { "…".into() } else { text }
        };
        // tokens another front end minted are names only, in no order of place, so the search
        // below does not apply: quote the span's own text, joined onto one line
        if self.toks.minted {
            return on_one_line();
        }
        let toks = &self.toks.toks;
        let first = toks.partition_point(|tok| tok.span.start < sp.start);
        let after = first
            + (toks[first..].iter())
                .take_while(|tok| tok.span.end <= sp.end)
                .count();
        let written =
            |tok: &&crate::token::Token| !tok.kind.is_virtual() && tok.span.end > tok.span.start;
        // A bracket is no part of the term that it encloses, so the span of `f (g x)` ends at `x`, and that of
        // `(f x) y` begins at `f`. An unmatched bracket is completed from the tokens just outside the span.
        let (mut depth, mut lacks_before) = (0usize, 0usize);
        for tok in &toks[first..after] {
            match tok.kind {
                LParen => depth += 1,
                RParen if depth == 0 => lacks_before += 1,
                RParen => depth -= 1,
                _ => {}
            }
        }
        let closers = toks[after..].iter().filter(written).take(depth);
        let openers = toks[..first]
            .iter()
            .rev()
            .filter(written)
            .take(lacks_before);
        let closers: Vec<_> = closers.take_while(|tok| tok.kind == RParen).collect();
        let openers: Vec<_> = openers.take_while(|tok| tok.kind == LParen).collect();
        let whole = (openers.iter().chain(&closers)).fold(sp, |whole, tok| whole.join(tok.span));
        let mut marks = self.toks.layout_on_one_line(whole).into_iter().peekable();
        // (each with whether it touches the word before it, as a projection does)
        let mut words: Vec<(&str, bool)> = Vec::new();
        let within = toks[first..after].iter().filter(written);
        for tok in openers.into_iter().rev().chain(within).chain(closers) {
            words.extend(
                marks
                    .next_if_eq(&(tok.span.start, "("))
                    .map(|_| ("(", false)),
            );
            let touches = matches!(tok.kind, ProjName | ProjNum(_));
            words.push((tok.span.text(self.src), touches));
            while let Some((_, mark)) = marks.next_if(|m| m.0 == tok.span.end && m.1 != "(") {
                words.push((mark, true));
            }
        }
        // tokens joined by spaces, except around the punctuation that is written tight
        let mut out = String::new();
        for (k, (w, touches)) in words.iter().enumerate() {
            let tight = k == 0 || *touches || matches!(*w, "." | "," | ")") || out.ends_with('(');
            if !tight {
                out.push(' ');
            }
            out.push_str(w);
        }
        // (no whole token of the file's lies in it: a term inside the raw body of imported syntax)
        if out.is_empty() { on_one_line() } else { out }
    }

    /// Build a kernel term, remembering the surface span it came from.
    pub fn mk(&mut self, span: Span, tm: antt_terms::syntax::Tm) -> TmId {
        let id = self.terms().add(tm);
        self.spans.entry(id).or_insert(span);
        id
    }

    /// Keep in `sink`, which outlives the task and is cleared here, what the task is deciding
    /// ([`Deciding`], noted by [`Elab::deciding`]): a task that unwinds at a resource limit
    /// leaves it there, and the refusal says what was being decided. It decides nothing but this: a refusal that was being
    /// worded ([`FailedTypes`], [`FailedFace`]) is given with its own kind at its own place, and one that was
    /// finished ([`Deciding::Finished`]) as it stood.
    pub fn keep_question_in(&mut self, sink: QuestionSink) {
        sink.replace(None);
        self.deciding = Some(sink);
    }

    /// Keep in `sink`, which outlives the task and is cleared here, a copy of [`Elab::goals`]: a task that unwinds at a
    /// resource limit leaves there the goals of the holes that it had met, and they are shown beside the refusal.
    /// A goal is text from the moment that its hole is met, and little of it changes later. No verdict, step, kernel item or cache
    /// record reads the copy.
    pub fn keep_goals_in(&mut self, sink: GoalSink) {
        sink.borrow_mut().clear();
        self.goals_kept = Some(sink);
    }

    /// Keep in `sink`, which outlives the task and is cleared here, what [`Elab::rests_on`] notes. A refusal that the session makes of a task which
    /// unwound at a limit then gives way to the note, as one that the task returns does.
    pub fn keep_what_was_not_admitted_in(&mut self, sink: NotAdmittedSink) {
        sink.borrow_mut().take();
        self.not_admitted = sink;
    }

    /// To be called when [`Elab::goals`] has changed from its entry `from` on (one was added or changed there, or the list was cut
    /// there): brings the copy that outlives the task up to it. Nothing when no copy is kept.
    pub(crate) fn goals_changed_from(&self, from: usize) {
        if let Some(kept) = &self.goals_kept {
            let mut kept = kept.borrow_mut();
            kept.truncate(from);
            let held = kept.len().min(self.goals.len());
            kept.extend_from_slice(&self.goals[held..]);
            debug_assert!(
                *kept == self.goals,
                "the goals were changed before entry {from}, and nobody said so"
            );
        }
    }

    /// Leave a note of what the task is doing from here on (nothing when no sink is kept). It stays until replaced:
    /// a later question replaces it while its guard lives and puts it back afterward, but a guard already alive
    /// now will erase it when dropped, so call this with none alive.
    pub(crate) fn deciding_from_here_on<Q: Into<Deciding>>(&self, what: impl FnOnce() -> Q) {
        // (but a finished refusal keeps its place, as in [`Elab::deciding`])
        if let Some(q) = &self.deciding
            && !self.a_refusal_is_noted()
        {
            q.replace(Some(what().into()));
        }
    }

    pub(crate) fn printing_beginnings(&self, bytes: usize) -> Beginnings {
        let (bound, before) = (
            self.beginnings.clone(),
            self.beginnings.replace(Some(bytes)),
        );
        Beginnings { bound, before }
    }

    /// Whether what is noted is a finished refusal, which keeps its place.
    pub(crate) fn a_refusal_is_noted(&self) -> bool {
        (self.deciding.as_ref())
            .is_some_and(|q| matches!(&*q.borrow(), Some(Deciding::Finished(_))))
    }

    /// Note a question until the guard is dropped (nothing is noted when no sink is kept, nor while a finished refusal is noted:
    /// [`Deciding::Finished`]).
    pub(crate) fn deciding<Q: Into<Deciding>>(
        &self,
        question: impl FnOnce() -> Q,
    ) -> DecidingGuard {
        // (while a finished refusal is noted nothing takes its place: whatever is asked or worded meanwhile serves only what
        // is sought to add to it)
        let sink = (self.deciding.as_ref()).filter(|_| !self.a_refusal_is_noted());
        let noted = sink.map(|_| question().into());
        let Some((sink, noted)) = sink.zip(noted) else {
            return DecidingGuard {
                question: None,
                enclosing: None,
            };
        };
        // (a question asked while another is noted puts that one back when its guard is dropped)
        DecidingGuard {
            enclosing: sink.replace(Some(noted)),
            question: Some(sink.clone()),
        }
    }

    /// What is told of the comparison at which a run stopped goes into `sink`, which outlives the task.
    pub fn keep_comparison_in(&mut self, sink: std::rc::Rc<ComparisonSink>) {
        sink.shown.replace(None);
        sink.by_then.replace(None);
        sink.failed.replace(None);
        self.comparing = Some(sink);
    }

    /// The entry of [`AmbientShared::opaque_fns`] for the function whose name's token is `tok`, if it is one now.
    pub(crate) fn opaque_fn(&self, tok: TokIx) -> Option<&OpaqueFn> {
        self.amb.opaque_fns.iter().rev().find(|o| o.0 == tok)
    }

    /// The name of the variable that stands for the function declared at `tok`: its own, or an item's whole name where a host's term would read its own as something else.
    pub(crate) fn name_in_hand(&self, tok: TokIx) -> Name {
        let among = |names: &[std::sync::Arc<str>]| names.iter().any(|it| **it == *self.text(tok));
        let whole = (self
            .seen
            .whole_where_taken(self.toks.declared(self.src, tok)))
        .filter(|whole| {
            let free = || self.stands_by_its_signature || !self.seen.name_taken(whole);
            among(&self.declared) && !among(&self.where_names) && free()
        });
        whole.map_or_else(|| self.name(tok), |whole| self.terms().name(&whole))
    }

    /// Each of [`AmbientShared::opaque_fns`] as a [`FunctionInHand`].
    fn functions_in_hand(&self) -> Vec<FunctionInHand> {
        let one = |(tok, lvl, skeleton, its, told): &OpaqueFn| {
            let telescope = telescope_in_hand(skeleton, told);
            (*lvl, self.name_in_hand(*tok), *its, telescope)
        };
        self.amb.opaque_fns.iter().map(one).collect()
    }

    /// [`Self::functions_in_hand`], and those that were ([`Self::were_in_hand`]): for a refusal that is told at the declaration's end.
    fn functions_in_hand_now_or_before(&self) -> Vec<FunctionInHand> {
        let one = |(tok, lvl, skeleton, its, told): &OpaqueFn| {
            let telescope = telescope_in_hand(skeleton, told);
            (*lvl, self.name_in_hand(*tok), *its, telescope)
        };
        (self.were_in_hand.iter().map(one))
            .chain(self.functions_in_hand())
            .collect()
    }

    /// [`Self::functions_in_hand`], each at its level in the context of the clause that is being read: for a refusal of the kernel's. While a clause is read, the kernel is
    /// mostly asked in that context or beneath it, where a level means what it means there. [`said_by_the_kernel`] takes a variable for the function only if it also has the
    /// function's name, which guards the questions that are asked in another context.
    fn functions_placed(&self) -> Vec<(Lvl, Name, Telescope)> {
        placed(&self.functions_in_hand(), None)
    }

    /// The refusal of what needs `name`, a declaration that was not admitted ([`ElabError::depends_on`]).
    pub(crate) fn rests_on(
        &self,
        span: Span,
        name: &str,
        msg: impl Into<crate::message::Message>,
    ) -> ElabError {
        let refusal = ElabError::depends_on(span, name, msg).came_out_of(self.ast.tree());
        (self.not_admitted.borrow_mut()).get_or_insert_with(|| Box::new(refusal.clone()));
        refusal
    }

    /// Where the metavariable `m` was introduced and what it stands for, as an error's place,
    /// under the name that a message shows it by.
    fn place_of(&self, m: antt_terms::syntax::MetaId) -> error::Related {
        error::Related::Introduced {
            name: self.metas.shown(m),
            describe: self.described(m),
            at: self.metas.entry(m).origin.site(),
        }
    }

    /// The solver's reason, for a refusal that has printed its two sides.
    pub fn because(&self, e: &unify::UnifyError) -> error::Why {
        self.the_solvers_reason(e).into()
    }

    /// [`Self::because`], as a clause.
    fn the_solvers_reason(&self, e: &unify::UnifyError) -> error::Legend {
        match self.the_solvers_reason_as_data(e) {
            (None, _) => error::Legend::default(),
            (Some(why), places) => error::Legend::of(
                crate::matter::reason::Clause::WhyDifferent { why: Box::new(why) },
                places,
            ),
        }
    }

    /// The solver's reason as data, if it has one, with the places that it names, in the order in which it names them. (Out of line: it is for a refusal.)
    #[cold]
    #[inline(never)]
    fn the_solvers_reason_as_data(
        &self,
        e: &unify::UnifyError,
    ) -> (Option<crate::matter::reason::Solvers>, Vec<error::Related>) {
        use crate::matter::reason::{Edit, LevelShown, Solvers, Sortless, StandsFor, Who};
        use crate::matter::{NotYet, Outstanding};
        use unify::UnifyError as U;
        let stale = |m: antt_terms::syntax::MetaId| {
            // (solved outright — not merely pruned or split into a fresh metavariable that is
            // itself still open: then the sides still show a metavariable and the reason speaks
            // to it)
            self.metas.is_solved_outright(self.terms(), m)
        };
        // (made where the first place is named: most refusals have no reason of the solver's, and the map is read off the whole text)
        let lines = std::cell::OnceCell::new();
        let lines = || lines.get_or_init(|| self.toks.lines(self.src));
        // (each mention that `who` makes is recorded as a place too, in the order made)
        let mut places = Vec::new();
        let mut who = |m: antt_terms::syntax::MetaId| {
            let o = &self.metas.entry(m).origin;
            places.push(error::Related::Introduced {
                name: self.metas.shown(m),
                describe: self.describes(o),
                at: o.site(),
            });
            Who {
                stands_for: StandsFor {
                    a_part: false,
                    of: self.origin_as_data(o),
                },
                shown_as: crate::matter::MetaName::shown_as(self.metas.shown(m)),
                at: self.place_of_text(lines(), o.site()),
            }
        };
        // (a reason's levels are printed HERE, with the level metavariables solved by now substituted, as a late failure's pair is: two printed levels,
        // then what each unsolved level metavariable that they show stands for, each once, in the order printed, and the same as places)
        let levels_now = |ls: &[&antt_terms::level::Level; 2]| {
            let names = self.metas.level_names(&self.level_names);
            let mut shown = ShownMetas::default();
            let mut show = |l: &antt_terms::level::Level| {
                shown.note_level(&self.metas, l);
                let printed =
                    self.metas
                        .zonk_level(l)
                        .show_with(&|p| match names.get(p.0 as usize) {
                            Some(n) => n.to_string(),
                            None => format!("?ℓ{}", p.0),
                        });
                crate::matter::ShownLevel::as_printed(printed)
            };
            let (a, b) = (show(ls[0]), show(ls[1]));
            let (stand_for, level_places): (Vec<LevelShown>, Vec<error::Related>) =
                (shown.levels.iter().map(|p| self.level_shown(lines(), *p))).unzip();
            (a, b, stand_for, level_places)
        };
        let mut level_places = Vec::new();
        let why = match e {
            U::Mismatch => None,
            U::Scope { meta, .. } | U::Occurs { meta } if stale(*meta) => None,
            U::Scope {
                meta,
                variable: (variable, _),
            } => {
                // (made first: the clause names the subject before those its prunings served)
                let subject = who(*meta);
                // (as the words have it: a remainder of prunings is described as the metavariable that it came from, whose scope is narrower than "in scope there")
                let mut root = *meta;
                let mut servers = Vec::new();
                let mut intersected = false;
                loop {
                    for (_, on_behalf) in self.narrowed_as_told.iter().filter(|it| it.0 == root) {
                        match on_behalf {
                            Some(k) if !servers.contains(k) => servers.push(*k),
                            Some(_) => {}
                            None => intersected = true,
                        }
                    }
                    match &self.metas.entry(root).origin {
                        meta::Origin::Projected { from, .. }
                        | meta::Origin::Refined { from, .. } => root = *from,
                        _ => break,
                    }
                }
                let edit = |m: antt_terms::syntax::MetaId| match &self.metas.entry(m).origin {
                    meta::Origin::Implicit { head, binder, .. } => Some(Edit::Implicit {
                        binder: self.named_implicit(binder),
                        head: self.named_bare(head, None),
                    }),
                    meta::Origin::Field { con, field, .. } => Some(Edit::Field {
                        field: self.named_implicit(field),
                        constructor: self.named_bare(con, None),
                    }),
                    meta::Origin::Placeholder { .. } => Some(Edit::Blank),
                    _ => None,
                };
                let seen_also_by = servers.iter().map(|k| who(*k)).collect();
                // the edit: at the one implicit whose scope excluded the variable when that is known (a single pruning), else at the root the reader wrote
                let edit = match servers.as_slice() {
                    [one] => edit(*one).or_else(|| edit(root)),
                    _ => edit(root),
                };
                Some(Solvers::OutOfScope {
                    subject,
                    variable: self.named_bare(variable, None),
                    seen_also_by,
                    intersected,
                    edit,
                })
            }
            U::Occurs { meta } => Some(Solvers::Occurs {
                subject: who(*meta),
            }),
            U::OffItsBoundary { meta } => Some(Solvers::OffItsBoundary {
                subject: who(*meta),
            }),
            U::LevelUnsolvable { lhs, rhs } => {
                let (one, other, stand_for, named) = levels_now(&[lhs, rhs]);
                level_places = named;
                Some(Solvers::Levels {
                    one,
                    other,
                    stand_for,
                })
            }
            // (about a metavariable that IS solved, and kept for that: with its value in place the two sides print alike, and this is the one thing that tells them apart)
            U::SolutionUniverse {
                meta,
                family,
                wants,
                has,
            } => {
                let (wants, has, stand_for, named) = levels_now(&[wants, has]);
                level_places = named;
                Some(Solvers::Universe {
                    subject: who(*meta),
                    family: *family,
                    wants,
                    has,
                    stand_for,
                })
            }
            U::SolutionPretype {
                meta,
                family,
                found,
                hint,
            } => {
                use unify::NoUniverse as N;
                Some(Solvers::NoUniverse {
                    subject: who(*meta),
                    family: *family,
                    found: match found {
                        N::Pretype => Sortless::Pretype,
                        N::Interval => Sortless::Interval,
                        N::Cofibrations => Sortless::Cofibrations,
                        N::Proofs => Sortless::Proofs,
                    },
                    hint: NotYet::of(Outstanding::WhatMakesItAPretype, (*hint).into()),
                })
            }
        };
        places.append(&mut level_places);
        (why, places)
    }

    /// Where a metavariable came from, as a datum of a message ([`meta::Origin::describe`] has the same in words).
    fn origin_as_data(&self, o: &meta::Origin) -> crate::matter::reason::Origin {
        use crate::matter::reason::Origin as Data;
        use crate::matter::{NotYet, Outstanding};
        let in_words =
            |what: &str| NotYet::of(Outstanding::WhatAMetavariableStandsFor, what.into());
        let head_named = |declared: &str| match self.head_in_the_text(o) {
            Some(written) => self.item_spelled(None, written, false),
            None => self.named_bare(declared, None),
        };
        match o {
            meta::Origin::Hole { .. } => Data::Hole,
            meta::Origin::Placeholder { .. } => Data::Blank,
            meta::Origin::Guarded { text, .. } => Data::TermThatWaits {
                written: (!text.is_empty()).then(|| self.quoted_as_kept(text)),
            },
            meta::Origin::Implicit { head, binder, .. } => Data::Implicit {
                binder: self.named_implicit(binder),
                head: head_named(head),
            },
            meta::Origin::Lifted { name, .. } => Data::WhereBound {
                function: self.named_bare(name, None),
            },
            meta::Origin::Field { con, field, .. } => Data::Field {
                field: self.named_implicit(field),
                constructor: head_named(con),
            },
            meta::Origin::Pruned { what, .. }
            | meta::Origin::Refined { what, .. }
            | meta::Origin::ConType { what, .. } => Data::InWords {
                said: in_words(what),
            },
            meta::Origin::Projected { field, what, .. } => Data::Component {
                field: self.label_named(field),
                of: in_words(what),
            },
        }
    }

    /// [`Self::described`] as a datum of a message.
    fn described_as_data(&self, m: antt_terms::syntax::MetaId) -> crate::matter::reason::StandsFor {
        let own = &self.metas.entry(m).origin;
        let mut root = own;
        while let meta::Origin::Pruned { from, .. }
        | meta::Origin::Refined { from, .. }
        | meta::Origin::Projected { from, .. } = root
        {
            root = &self.metas.entry(*from).origin;
        }
        crate::matter::reason::StandsFor {
            a_part: !std::ptr::eq(own, root),
            of: self.origin_as_data(root),
        }
    }

    /// The error of a refusal that the kernel gave when it was asked in `cx` or beneath it. The variables of `cx` have the names that a goal there shows them
    /// by, so what the text at the place writes is shown as it writes it, and the refusal says which of the variables shown are out of scope there, as the
    /// elaborator's own refusals do. Without the context they have their binders' names: the text's `x` could be shown `x'`, and a variable that it
    /// hides `x`.
    pub fn kernel_error_in(
        &self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        e: Denied,
        fallback: Span,
    ) -> ElabError {
        let there = self.shown_there(cx, st, &e, Asker::NOBODY);
        self.kernel_error_by(e, fallback, there.map(|there| (cx, there)))
    }

    /// `place`: the context in which the kernel was asked, if the caller has it ([`Self::kernel_error_in`]).
    fn kernel_error_by(
        &self,
        e: Denied,
        fallback: Span,
        place: Option<(&Cx, ShownThere)>,
    ) -> ElabError {
        let at = e.term.and_then(|t| self.spans.get(&t).copied());
        let limit = e.limit.map(error::Limit::of);
        let (said, _, _, whose) = self.said_and_whose(&e, place, Asker::NOBODY);
        let whose = self.open_levels_in(&e, &said).then(whose);
        let refused = error::refused_by_the_kernel((e.kind, limit), said);
        whose
            .finds(at.unwrap_or(fallback), |whose| {
                crate::matter::kernel_rejected::Finding::RefusedByTheKernel { refused, whose }
            })
            .limited_by(limit)
    }

    /// The clause on the open levels that `said`, the words of `e`, show. The kernel takes such a level for a fixed one.
    fn open_levels_in(&self, e: &Denied, said: &crate::message::Parts) -> error::Legend {
        let mut open = ShownMetas::default();
        for part in e.parts().iter().filter(|_| self.metas.a_level_is_open()) {
            if let antt_terms::error::Part::Term(shown) = part {
                (self.metas).unsolved_levels_in(self.terms(), shown.term(), &mut open.levels);
            }
        }
        // (a long term is cut)
        open.levels.retain(|p| {
            let name = self.metas.level_meta_legend(*p).name;
            said.as_slice().iter().map(Part::print).any(|text| {
                let mut ends = text.match_indices(&name).map(|it| it.0 + name.len());
                ends.any(|end| !text[end..].starts_with(|c: char| c.is_ascii_digit()))
            })
        });
        self.whose_blanks(&open)
    }

    /// What the kernel says in `e` ([`Self::said_by_the_kernel`]), and the clause on what it shows: the variables that the text at `place` cannot write, then the
    /// definitions with holes, in the order of the elaborator's own refusals. `asker`: what a tactic that quotes the kernel adds ([`Asker`]); with the words come its terms,
    /// printed by the same names, and the names of its binders.
    fn said_and_whose(
        &self,
        e: &Denied,
        place: Option<(&Cx, ShownThere)>,
        asker: Asker<'_>,
    ) -> (crate::message::Parts, Vec<Part>, Vec<String>, error::Legend) {
        let holed = match self.seen.something_stands_by_its_signature() {
            true => {
                let shown: Vec<TmId> = (e.parts().iter())
                    .filter_map(|part| match part {
                        antt_terms::error::Part::Term(shown) => Some(shown.term()),
                        _ => None,
                    })
                    .collect();
                self.holed_among_these(None, &shown, &[])
            }
            false => error::Legend::default(),
        };
        let Some((cx, shown_there)) = place else {
            // (the asker then prints what it has by itself)
            let said = self.said_by_the_kernel(e, &self.functions_placed());
            return (said, Vec::new(), Vec::new(), holed);
        };
        let ShownThere {
            said,
            beside,
            names,
            depth,
            beneath,
        } = shown_there;
        let mut places = Vec::new();
        let said = crate::m![error::beneath_unwritten(&beneath, &mut places), said];
        // (Of an induction hypothesis that no pattern has named it is said whose it is, if that is known, and else nothing: the text has no place to name it. Nothing is
        // said of a binder beneath the place, which is no variable of the place: of the asker's the refusal says that its terms stand beneath it.)
        let reach = cx.reach();
        let mut shown = ShownMetas::default();
        for part in said.as_slice().iter().chain(&beside) {
            let more = names.not_in_scope_in(part, &|l| cx.made_for(self, l), &|l| {
                cx.blank_that_binds(self.terms(), l)
            });
            let told = |v: &&NotInScope| {
                (v.level as usize) < depth
                    && (matches!(v.made_for, Some(MadeFor::AHypothesis(..)))
                        || !reach.is_an_unnamed_hypothesis(Lvl(v.level)))
            };
            let told: Vec<NotInScope> = more.iter().filter(told).cloned().collect();
            shown.not_in_scope.extend(told.into());
        }
        let bound = (names.names[depth..].iter())
            .take(asker.bound.len())
            .cloned()
            .collect();
        let whose = self.not_in_scope(&shown).then(holed).also_naming(places);
        (said, beside, bound, whose)
    }

    /// [`Self::kernel_error_in`] apart, for a refusal that quotes the kernel's words in a sentence of its own: the place, the words, and the clause on what they show.
    pub(crate) fn said_by_the_kernel_in(
        &self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        e: &Denied,
        fallback: Span,
        asker: Asker<'_>,
    ) -> (
        Span,
        crate::message::Parts,
        Vec<Part>,
        Vec<String>,
        error::Legend,
    ) {
        let at = e.term.and_then(|t| self.spans.get(&t).copied());
        let place = self.shown_there(cx, st, e, asker).map(|there| (cx, there));
        let (said, beside, bound, whose) = self.said_and_whose(e, place, asker);
        (at.unwrap_or(fallback), said, beside, bound, whose)
    }

    /// The terms of the kernel's refusal `e`, which was asked in `cx` or beneath it, and the asker's own, all shown by ONE assignment of names, the display's
    /// ([`Cx::show_beneath`]). `None` if the names that the kernel hands back with a term do not begin with the binders of `cx` and then the asker's: it was asked
    /// elsewhere, and `cx` says nothing of its terms.
    fn shown_there(
        &self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        e: &Denied,
        asker: Asker<'_>,
    ) -> Option<ShownThere> {
        use antt_terms::error::Part as Said;
        let depth = cx.k.lvl().0 as usize;
        let mut binders: Vec<Name> = (0..depth as u32)
            .rev()
            .map(|i| cx.k.lookup(st, i).expect("a variable of the context").name)
            .collect();
        binders.extend(asker.bound.iter().map(|b| b.0));
        // (the contexts of one refusal's terms lie one beneath another: the longest holds them all)
        let terms = || {
            e.parts().iter().filter_map(|part| match part {
                Said::Term(shown) => Some(shown),
                _ => None,
            })
        };
        for shown in terms() {
            if shown.names().len() > binders.len() && shown.names().starts_with(&binders) {
                binders = shown.names().to_vec();
            }
        }
        let beneath_the_place = |shown: &antt_terms::error::Shown| {
            shown.names().len() >= depth && binders.starts_with(shown.names())
        };
        if !terms().all(beneath_the_place) {
            return None;
        }
        let kind = |k: usize| match asker.bound.get(k) {
            Some((_, true)) => LevelKind::Dim,
            Some((_, false)) => LevelKind::Term,
            None => LevelKind::Prf,
        };
        let beneath: Vec<_> = (binders[depth..].iter().enumerate())
            .map(|(k, name)| (*name, kind(k)))
            .collect();
        let zonked = |t| (self.metas).zonk_to_show_what_the_kernel_shows(self.terms(), t);
        let theirs = terms().map(|shown| (shown.names().len() - depth, zonked(shown.term())));
        let own = asker.beside.iter().copied();
        // (With what the text writes put for what it cannot write: matches §20.7a. That reads values back, which a task at a limit cannot do.)
        let written = WrittenHere::default();
        let asked: Vec<(usize, TmId)> = (theirs.chain(own))
            .map(|(k, t)| match e.limit {
                None => (
                    k,
                    cx.put(self, st, &written, false, ((depth + k) as u32, t)),
                ),
                Some(_) => (k, t),
            })
            .collect();
        let (mut shown, names) = cx.show_beneath(st, self, &beneath, &asked);
        let beside = shown.split_off(shown.len() - asker.beside.len());
        // The binders beneath the place that the kernel's terms mention. The kernel hands back names alone, and a dimension is written with its type. So one that is not the
        // asker's must be found in the asker's term, or be seen to be a dimension by a path that is applied at it; else nothing is said.
        let (of_the_asker, went_under) = (asker.bound.len(), &binders[depth..]);
        let in_its_term = (asker.beside.iter().find(|(k, _)| *k == of_the_asker))
            .zip(went_under.get(of_the_asker..))
            .map_or_else(Vec::new, |((_, t), names)| {
                derived::dimensions_among_the_binders(self.terms(), *t, names)
            });
        let (mut mentioned, mut dimensions): (Set<u32>, Set<u32>) = Default::default();
        for (k, t) in &asked[..shown.len()] {
            derived::free_levels(self.terms(), *t, (depth + k) as u32, &mut |l| {
                if l as usize >= depth {
                    mentioned.insert(l);
                }
            });
            derived::levels_a_path_is_applied_at(self.terms(), *t, (depth + k) as u32, &mut |l| {
                dimensions.insert(l);
            });
        }
        let told = |l: u32| {
            let k = l as usize - depth;
            let dimension = (asker.bound.get(k).map(|b| b.1))
                .or_else(|| *in_its_term.get(k - of_the_asker)?)
                .or(dimensions.contains(&l).then_some(true))?;
            let name = crate::names::shown(&names.names[l as usize]);
            Some((name.into_owned(), dimension))
        };
        let told: Option<Vec<_>> = mentioned.into_sorted().map(told).collect();
        let mut shown = shown.into_iter();
        let mut said = crate::message::Parts::default();
        for part in e.parts() {
            match part {
                Said::Words(words) => said.push(words.clone()),
                Said::Limit(limit) => said.push(antt_text::words::in_words(limit).to_string()),
                Said::Term(_) => said.push(shown.next().expect("a print for each term")),
            }
        }
        Some(ShownThere {
            said,
            beside,
            names,
            depth,
            beneath: told.unwrap_or_default(),
        })
    }

    /// [`said_by_the_kernel`], its terms copied by this elaborator's copier, with the metavariables and level metavariables that it has solved substituted. `functions`: see
    /// [`said_by_the_kernel`].
    #[expect(
        clippy::disallowed_methods,
        reason = "said_by_the_kernel calls Seen::printed beside each copy"
    )]
    fn said_by_the_kernel(
        &self,
        e: &Denied,
        functions: &[(Lvl, Name, Telescope)],
    ) -> crate::message::Parts {
        said_by_the_kernel(
            e,
            &self.seen,
            || self.copier(),
            |t| (self.metas).zonk_to_show_what_the_kernel_shows(self.terms(), t),
            functions,
        )
    }

    /// The names that a host has put behind `name`, each whole: `x.old`.
    fn lent_behind<'s>(&'s self, name: &'s str) -> impl Iterator<Item = &'s str> {
        (self.opened_here().iter().map(|o| o.name.as_str()))
            .filter(move |it| (it.strip_prefix(name)).is_some_and(|rest| rest.starts_with('.')))
    }

    /// [`Self::opened`], as the text in hand has it.
    pub(crate) fn opened_here(&self) -> &std::sync::Arc<[crate::scope::OpenedHere]> {
        self.amb.opened_in_a_guest.as_ref().unwrap_or(&self.opened)
    }

    /// The context that a declaration's elaboration begins with, over the kernel's `k`. Call it after [`Elab::gather`]: if fillings are
    /// gathered, the context notes its binders' names for [`Cx::writable_at_levels`].
    pub(crate) fn root(&self) -> Cx {
        let mut cx = Cx::new(KCxt::empty());
        if matches!(self.gathers, Gather::Fillings(_)) {
            cx.surface = surface::Surface::noting_names();
        }
        cx
    }

    /// Says what this elaboration gathers beside its result, before anything is elaborated.
    pub(crate) fn gather(&mut self, what: Gather) {
        self.gathers = what;
    }

    /// Whether `t`, a term of a goal's record, printed bare reads as the display would have shown it: it mentions none of the index unifier's toolkit ([`tidy`]).
    fn reads_bare(&self, t: TmId) -> bool {
        !tidy::mentions_toolkit(self, t)
    }

    /// `t`, a term of a goal's record, with the metavariables solved by now filled in, if that changes it and the
    /// result can be printed ([`Self::reads_bare`]). Otherwise the text printed from `t` stays; so it does where the result may be larger
    /// than [`SHOWN_STEPS`] nodes (`sizes`: [`meta::MetaCxt::zonked_size`]'s). A term that holds no metavariable costs no step.
    fn filled_in(
        &self,
        st: &mut Reader<'_, '_>,
        sizes: &mut crate::hash::Map<TmId, (u64, bool)>,
        (t, over): (TmId, u32),
        (of, is): (AtTheEnd<'_>, InARecord),
    ) -> Result<Option<TmId>, antt_terms::store::ResourceLimitExceeded> {
        if !(self.metas).holds_any_metavariable(self.seen.terms(), t) {
            return Ok(None);
        }
        let (filled, anew) = self.zonk_at_the_end(st, Some(sizes), t)?;
        Ok(anew.then(|| self.as_the_text_writes_at_the_end(st, of, (over, filled), is)))
    }

    /// `t`, a term of a goal's record over `over` variables that has been filled in, with what the text writes put for what a solution has brought in and the text cannot write (matches §20.7a).
    /// It reads values back. A limit that strikes in the evaluator cannot be caught and gone on from, so near the step limit `t` is left as it is.
    fn as_the_text_writes_at_the_end(
        &self,
        st: &mut Reader<'_, '_>,
        (job, names): AtTheEnd<'_>,
        (over, t): (u32, TmId),
        is: InARecord,
    ) -> TmId {
        let Some((place, written)) = self.places_of_goals.get(&job) else {
            return t;
        };
        let (forms, cap) = (
            written.forms_at_the_end(self),
            crate::report::GOAL_PRINT_CAP,
        );
        let t = forms.map_or(t, |forms| forms.put(self, (over, t), is, cap));
        let Some(place) = place else { return t };
        // (the record shows a function by its own name, or has a line that says which function it is)
        let shown = |f: &&FunctionInHand| names.written.get(f.0.0 as usize) == Some(&true);
        if self.seen.max_steps().saturating_sub(st.steps()) <= 4 * SHOWN_STEPS {
            self.seen.limit_felt(error::Limit::Steps);
            return t;
        }
        if st.steps_left() <= 4 * SHOWN_STEPS {
            return t;
        }
        let in_hand = self.functions_in_hand_now_or_before();
        let (of, shown) = ((self.seen, &self.metas), in_hand.iter().filter(shown));
        place.asking(of, st, shown, |at, st| {
            written.put_in_a_record(at, st, (over, t), is)
        })
    }

    /// [`meta::MetaCxt::zonk_to_show`] of `t`, a term of a goal's record, and whether the result is another term that can be
    /// printed ([`Self::reads_bare`]). With `sizes`, `t` is handed back as it is where the result may be larger than [`SHOWN_STEPS`] nodes.
    /// For the end of the task, when the declaration's result is settled: a resource limit met here is handed back and not
    /// raised, so it costs what was to be filled in and not the declaration.
    fn zonk_at_the_end(
        &self,
        st: &mut Reader<'_, '_>,
        sizes: Option<&mut crate::hash::Map<TmId, (u64, bool)>>,
        t: TmId,
    ) -> Result<(TmId, bool), antt_terms::store::ResourceLimitExceeded> {
        let ts = self.seen.terms();
        caught(st, |st| {
            if sizes.is_some_and(|sizes| self.metas.zonked_size(ts, sizes, t) > SHOWN_STEPS) {
                return (t, false);
            }
            let filled = self.metas.zonk_to_show(ts, st, t);
            let anew = filled != t && self.reads_bare(filled);
            (filled, anew)
        })
    }

    /// [`meta::MetaCxt::blanks_bound_once`] of `t`, a term of a goal's record over the first `depth` variables of the context that `names` names, with the solutions
    /// filled in. `past_the_bound`: whether a tree that is past the rule's bound is gone into; not a line's value. `None`: `t` is printed as it is. For the very end of the task, as
    /// [`Self::zonk_at_the_end`] is: a resource limit met here costs the `let`s and nothing else.
    fn bound_once(
        &self,
        st: &mut Reader<'_, '_>,
        kept: &mut blanks_bound_once::Kept<'a>,
        (t, depth): (TmId, u32),
        past_the_bound: bool,
        unwritable: &[bool],
    ) -> Option<TmId> {
        let ts = self.seen.terms();
        let over = blanks_bound_once::Context {
            past_the_bound,
            depth,
            cannot_be_written: &|level| unwritable.get(level as usize) == Some(&true),
            reads_bare: &|t, _| self.reads_bare(t),
            eliminated_after: &|sort| {
                (self.seen.data_read(sort.data)).map(|d| d.elim_prefix(sort.sort))
            },
            under_its_binders: &|item, binders| match ts.get(item) {
                Tm::Def(d, _) => {
                    let body = self.seen.def_body_read(d)?.term()?;
                    (0..binders).try_fold(body, |body, _| match ts.get(body) {
                        Tm::Lam(_, under) | Tm::ILam(_, under) | Tm::CLam(_, under) => Some(under),
                        _ => None,
                    })
                }
                Tm::RecordTy(record, _) => (self.seen.record_read(record))
                    .filter(|r| r.nparams() == binders)
                    .map(|r| ts.add(Tm::RecTy(r.fields))),
                _ => None,
            },
        };
        let bound = caught(st, |st| {
            (self.metas).blanks_bound_once(ts, st, kept, t, &over)
        });
        bound.ok().flatten()
    }

    /// What of a goal's `record` is to be printed again. `goal` is the goal's type as it is to be shown, where that is not as recorded. Each
    /// listed line and each face's value is filled in, and its blanks are bound once ([`Self::bound_once`]).
    /// What is listed is worked out again by [`Cx::render`]'s rule over the terms that the record will show: a
    /// line goes if only a metavariable's arguments mentioned its binder and the solution does not, or if the metavariable is still open and
    /// the printer leaves the binder out of its arguments. None comes, since a solution is closed.
    /// The context stays as recorded at a resource limit, and if `goal`, filled in from the type before it was tidied, names a binder with no line.
    /// A face's value that would name such a binder stays as recorded.
    fn record_anew(
        &self,
        st: &mut Reader<'_, '_>,
        kept: &mut blanks_bound_once::Kept<'a>,
        (record, job): (RecordTerms, usize),
        goal: Option<TmId>,
        mut bound: Vec<super::Bound>,
        (wide, wide_values): (&[usize], Vec<WideValue>),
    ) -> Option<Reprint> {
        let ts = self.seen.terms();
        let wide = record.types_of(wide);
        let depth = record.names.names.len() as u32;
        let mut line_of: Vec<Option<usize>> = vec![None; depth as usize];
        for (at, line) in record.lines.iter().enumerate() {
            line_of[line.level as usize] = Some(at);
        }
        // (by what the prints show: a variable that is left out of a metavariable's arguments is not mentioned there)
        let left_out = |l: u32| record.names.unwritable.get(l as usize) == Some(&true);
        // (a function in hand has no line: the text writes it by its own name, applied)
        let is_told = |l: u32| {
            line_of[l as usize].is_some() || (left_out(l) && record.names.written[l as usize])
        };
        let (of, bound_before) = ((job, &record.names), bound.len());
        let faces: Vec<FaceTerms> = (record.faces.iter())
            .filter_map(|face| {
                let of = (of, InARecord::Face(None));
                let filled = self.filled_in(st, &mut kept.sizes, (face.value, depth), of);
                let filled = filled.ok()?;
                let plain = filled.unwrap_or(face.value);
                let anew =
                    self.bound_once(st, kept, (plain, depth), true, &record.names.unwritable);
                bound.extend(anew.map(|term| super::Bound {
                    term,
                    plain,
                    as_recorded: filled.is_none(),
                }));
                let value = anew.or(filled)?;
                let mut has_its_lines = true;
                let seen = &mut Default::default();
                derived::free_levels_once_shown(ts, seen, value, depth, &left_out, &mut |l| {
                    has_its_lines &= is_told(l)
                });
                has_its_lines.then_some(FaceTerms { at: face.at, value })
            })
            .collect();
        let under_a_face: Vec<TmId> = (faces.iter().map(|face| face.value))
            .chain(bound[bound_before..].iter().map(|it| it.plain))
            .collect();
        let face_shown = |face: &FaceTerms| {
            let anew = faces.iter().find(|anew| anew.at == face.at);
            (anew.unwrap_or(face).value, depth)
        };
        let (mut mentioned, mut walked) = (vec![false; depth as usize], Default::default());
        // the shown terms whose mentions are still to be read, and the lines that are still to be listed
        let mut terms: Vec<(TmId, u32)> = (goal.or(record.goal).map(|t| (t, depth)).into_iter())
            .chain(record.faces.iter().map(face_shown))
            .chain(record.beside.iter().copied())
            .collect();
        let mut to_list: Vec<usize> = (0..record.lines.len())
            .filter(|at| !record.lines[*at].if_mentioned)
            .collect();
        let mut anew: Vec<Option<LineAnew>> = vec![None; record.lines.len()];
        let (mut at_a_limit, mut unlisted) = (false, false);
        loop {
            if let Some(at) = to_list.pop() {
                let line = &record.lines[at];
                if anew[at].is_some() {
                    continue;
                }
                let sizes = &mut kept.sizes;
                let [a_type, its_value] =
                    [InARecord::Type, InARecord::ValueOf(line.level)].map(|is| (of, is));
                let ty = (line.ty).map(|t| self.filled_in(st, sizes, (t, depth), a_type));
                let value = (line.value).map(|value| self.filled_in(st, sizes, value, its_value));
                let (Ok(ty), Ok(value)) = (ty.transpose(), value.transpose()) else {
                    at_a_limit = true;
                    break;
                };
                let value = value.flatten().zip(line.value.map(|(_, d)| d));
                let filled = ty.flatten();
                let ty = (filled.or(line.ty)).and_then(|plain| {
                    let term =
                        self.bound_once(st, kept, (plain, depth), true, &record.names.unwritable)?;
                    bound.push(super::Bound {
                        term,
                        plain,
                        as_recorded: filled.is_none(),
                    });
                    Some(term)
                });
                let ty = ty.or(filled);
                // (the value likewise, at the depth that it is scoped at)
                let value = (value.or(line.value))
                    .and_then(|(plain, d)| {
                        let term =
                            self.bound_once(st, kept, (plain, d), false, &record.names.unwritable)?;
                        bound.push(super::Bound {
                            term,
                            plain,
                            as_recorded: value.is_none(),
                        });
                        Some((term, d))
                    })
                    .or(value);
                let against = value.and(filled.or(line.ty));
                terms.extend(ty.or(line.ty).map(|t| (t, depth)));
                terms.extend(value.or(line.value));
                anew[at] = Some(LineAnew {
                    at,
                    ty,
                    value,
                    against,
                    held_a_form: (self.unfolds.as_ref().zip(line.value))
                        .is_some_and(|(lifts, (value, _))| lifts.named_in(ts, &[value])),
                    unnamed: false,
                });
            } else if let Some((t, d)) = terms.pop() {
                derived::free_levels_once_shown(ts, &mut walked, t, d, &left_out, &mut |l| {
                    if !std::mem::replace(&mut mentioned[l as usize], true) {
                        unlisted |= !is_told(l);
                        to_list.extend(line_of[l as usize]);
                    }
                });
            } else {
                break;
            }
        }
        for (line, anew) in record.lines.iter().zip(&mut anew) {
            if let Some(anew) = anew {
                anew.unnamed = line.anonymous && !mentioned[line.level as usize];
            }
        }
        let as_recorded = |line: &Option<LineAnew>| {
            (line.as_ref()).is_some_and(|l| l.ty.is_none() && l.value.is_none() && !l.unnamed)
        };
        let lines = (!at_a_limit && !unlisted && !anew.iter().all(as_recorded))
            .then(|| anew.into_iter().flatten().collect());
        let anew = goal.is_some() || lines.is_some() || !faces.is_empty();
        let anything = anew || !wide.is_empty() || !wide_values.is_empty();
        let mut names = record.names;
        names.under_a_face.extend(under_a_face);
        anything.then_some(Reprint {
            goal,
            lines,
            faces_against: goal.or(record.goal).filter(|_| !faces.is_empty()),
            faces,
            bound,
            wide,
            wide_values,
            names,
            // (as the task ends: a solution may bring a level metavariable that was made after the hole was met)
            level_names: self.metas.level_names(&self.level_names),
            place: record.place,
            to_read: None,
        })
    }

    /// [`Reprint::to_read`] of `record`, which `anew` fills in. `types`: [`NfSpec::types`], for the variables that have no line.
    #[allow(clippy::type_complexity)]
    fn to_read(
        &self,
        (record, types): (&RecordTerms, &[(TmId, u32)]),
        anew: &Reprint,
    ) -> (read_again::Around, Vec<(Option<usize>, TmId)>) {
        let (ts, depth) = (self.seen.terms(), record.names.names.len() as u32);
        let mut entries = vec![(None, None); depth as usize];
        for &(ty, level) in types.iter().filter(|it| read_again::is_small(ts, it.0)) {
            entries[level as usize].0 = Some(ty);
        }
        let applies = |t: &TmId| {
            let mut any = false;
            ts.for_each_reachable(&[*t], |_, form| {
                any |= matches!(form, Tm::App(..) | Tm::Con(..))
            });
            any && read_again::is_small(ts, *t)
        };
        let goal = record.goal.filter(|_| anew.goal.is_none());
        let mut stand = Vec::from_iter(goal.filter(applies).map(|t| (None, t)));
        let mut now = vec![(None, None); record.lines.len()];
        for line in anew.lines.iter().flatten() {
            now[line.at] = (line.ty, line.value);
        }
        // (the innermost first, should the readings run out)
        for (at, (line, (ty, value))) in record.lines.iter().zip(now).enumerate().rev() {
            let stands = line.ty.filter(|_| ty.is_none()).filter(applies);
            stand.extend(stands.map(|t| (Some(at), t)));
            let below = |(t, over): (TmId, u32)| {
                let fit = read_again::is_small(ts, t) && !self.metas.holds_any_metavariable(ts, t);
                moved_down(ts, fit.then_some(t)?, over.checked_sub(line.level)?)
            };
            let value = value.or(line.value).map(below);
            let ty = ty.or(line.ty).and_then(|t| below((t, depth)));
            // (a definition without its value would be read as a variable, so it stays unknown)
            let value = value.flatten();
            entries[line.level as usize] = (ty.filter(|_| value.is_some() || !line.defined), value);
        }
        let around = read_again::Around {
            kinds: record.names.kinds.clone(),
            assumed: record.assumed.clone(),
            entries,
            ambient: record.ambient.clone(),
        };
        (around, stand)
    }

    /// The end of every kind of declaration's task, when its result is settled; `refusal`: the error that ends it. What is left serves the words, and some of it goes by answers of the
    /// display. So a limit on steps, toil or bytes that is met here costs words and the group's record, and holds the module's file to that limit; it costs no verdict.
    /// `root`: the context that every other context of this elaboration was made from ([`Self::root`]).
    pub(crate) fn finish(
        &mut self,
        root: &Cx,
        st: &mut Reader<'_, '_>,
        refusal: Option<&ElabError>,
    ) {
        use antt_terms::store::Resource::{Steps, StoreBytes, Toil};
        std::mem::take(&mut self.idle).tell_what_holds_in_some_cases_only(&mut self.notes);
        self.note_the_terms_that_wait(refusal.map(|it| it.span));
        let seen = self.seen;
        let done = caught(st, |st| {
            self.finish_nf_jobs(root, st, refusal);
            self.finish_goal_records(st);
        });
        if let Err(met) = done {
            // (A run for the editor that stops is made again without its records. The other limits are not the task's own counts.)
            if self.record_info || !matches!(met.resource, Steps | Toil | StoreBytes) {
                std::panic::resume_unwind(Box::new(met));
            }
            self.seen = seen;
            self.nf_jobs.clear();
            seen.limit_felt(error::Limit::of(met.resource));
            let why = antt_text::words::in_words(&met);
            let why = format!(
                "a resource limit was met while this goal was made ready to show, so a `?N` in it may be solved by now: {why}"
            );
            (self.goals.iter_mut().filter(|g| g.unreachable.is_none()))
                .for_each(|g| g.normal_note = Some(why.clone()));
            self.goals_changed_from(0);
        }
    }

    /// The very last step of the task: the goals' records are filled in whole ([`Self::record_anew`]). It comes after everything else
    /// that the task's steps count, [`Self::finish_nf_jobs`], so a limit met here costs a goal's context its
    /// filling in, or a warning, or what [`Self::finish`] says.
    fn finish_goal_records(&mut self, st: &mut Reader<'_, '_>) {
        let mut jobs = std::mem::take(&mut self.nf_jobs);
        let mut kept = blanks_bound_once::Kept::over(self.seen.terms());
        for (nth, job) in jobs.iter_mut().enumerate() {
            let Some(record) = job.record.take() else {
                continue;
            };
            let wide: Vec<usize> = (self.goals.get(job.goal).into_iter())
                .flat_map(|g| g.context.iter().enumerate())
                .filter(|(_, e)| crate::report::hypothesis_is_wide(e))
                .map(|(at, _)| at)
                .collect();
            let wide_values =
                (self.goals.get(job.goal)).map_or(Vec::new(), |g| record.wide_values(g));
            // (a match defines opened names, so their types alone would bind them as variables)
            let types = (job.spec.as_ref().ok().filter(|spec| spec.opened.is_empty()))
                .map_or(&[][..], |spec| &spec.types);
            let as_recorded = || Reprint {
                goal: None,
                lines: None,
                faces: Vec::new(),
                faces_against: None,
                bound: Vec::new(),
                wide: Vec::new(),
                wide_values: Vec::new(),
                names: record.names.clone(),
                level_names: self.metas.level_names(&self.level_names),
                place: record.place.clone(),
                to_read: None,
            };
            // (nothing to fill in: no step is spent on it)
            if !record.open {
                let anew = job.reprint.get_or_insert_with(as_recorded);
                (anew.wide, anew.wide_values) = (record.types_of(&wide), wide_values);
                anew.to_read = Some(self.to_read((&record, types), anew));
                continue;
            }
            let (unchanged, recorded) = (as_recorded(), record.clone());
            let mut goal = job.reprint.as_ref().and_then(|re| re.goal);
            // (a type that is plainly its own normal form has had no filling in: a level metavariable may stand in it)
            if let (Err(why), Some(t)) = (&job.spec, record.goal)
                && why.is_empty()
            {
                let (depth, of) = (record.names.names.len() as u32, (nth, &record.names));
                let of = (of, InARecord::Type);
                let filled = self.filled_in(st, &mut kept.sizes, (t, depth), of);
                goal = filled.ok().flatten();
            }
            let bound = (goal.or(record.goal)).and_then(|plain| {
                let names = &record.names;
                let whole = (plain, names.names.len() as u32);
                let term = self.bound_once(st, &mut kept, whole, true, &names.unwritable)?;
                Some(super::Bound {
                    term,
                    plain,
                    as_recorded: goal.is_none(),
                })
            });
            let goal = bound.as_ref().map(|bound| bound.term).or(goal);
            let bound = bound.into_iter().collect();
            job.reprint = self.record_anew(
                st,
                &mut kept,
                (record, nth),
                goal,
                bound,
                (&wide, wide_values),
            );
            let anew = job.reprint.get_or_insert(unchanged);
            anew.to_read = Some(self.to_read((&recorded, types), anew));
        }
        self.nf_jobs = jobs;
    }

    /// The first step of [`Self::finish_nf_jobs`]. `jobs`: [`Elab::nf_jobs`].
    fn fill_in_the_jobs(&mut self, root: &Cx, st: &mut Reader<'_, '_>, jobs: &mut [NfJob]) {
        let ts = self.seen.terms();
        let contexts = root.postponed.of_jobs.take();
        for (nth, job) in jobs.iter_mut().enumerate() {
            let filled_in = |it: &mut TermNoted| std::mem::replace(&mut it.filled_in, true);
            if job.asked.as_mut().is_some_and(filled_in) {
                continue;
            }
            let Ok(spec) = &mut job.spec else { continue };
            if let Some((k, lets)) = contexts.get(&nth) {
                let until = st.steps() + st.steps_left().saturating_sub(1);
                let read = |st: &mut Reader<'_, '_>| types_named_by((k, lets), st, ts, spec);
                match st.broken_off_at(until, read) {
                    Some(types) => spec.types = types,
                    None => self.seen.limit_felt(error::Limit::Steps),
                }
            }
            // (the zonk is counted in the task's steps — one per node of the graph that it walks, when any
            // metavariable was solved; a refusal here costs this goal its normal form, not the declaration)
            let goal = spec.goal;
            // (the types of fields and lines were kept only if they hold no metavariable, and variables hold none)
            let filled = match job.fields.is_empty() && job.lines.is_empty() && !job.paths {
                true => self.zonk_at_the_end(st, None, goal),
                false => Ok((goal, false)),
            };
            let (zonked, anew) = match filled {
                Ok(z) => z,
                // (the reason quotes the kernel's sentence for the limit, except the step limit, the usual one here)
                Err(limit) => {
                    let what = job.asked.as_ref().map_or("type", |_| "term");
                    job.spec = Err(match limit.resource {
                        antt_terms::store::Resource::Steps => format!(
                            "filling in its solved metavariables went past the declaration's step limit — lift the {what} into a definition for `antt nf`"
                        ),
                        _ => format!(
                            "filling in its solved metavariables met a resource limit: {}",
                            antt_text::words::in_words(&limit)
                        ),
                    });
                    continue;
                }
            };
            let zonked = match zonked == goal {
                true => goal,
                false => {
                    let of = (nth, &spec.names);
                    let whole = (spec.depth, zonked);
                    self.as_the_text_writes_at_the_end(st, of, whole, InARecord::Type)
                }
            };
            if anew {
                job.reprint = Some(Reprint {
                    goal: Some(zonked),
                    lines: None,
                    faces: Vec::new(),
                    faces_against: None,
                    bound: Vec::new(),
                    wide: Vec::new(),
                    wide_values: Vec::new(),
                    names: spec.names.clone(),
                    level_names: self.metas.level_names(&self.level_names),
                    place: spec.place.clone(),
                    to_read: None,
                });
            }
            spec.goal = zonked;
            if zonked != goal
                && let Some((Some(place), _)) = self.places_of_goals.get(&nth)
            {
                let before = std::mem::take(&mut spec.opened);
                (spec.opened, spec.wholes) =
                    (place.written).opened_in(ts, &spec.lets, (zonked, spec.depth));
                for name in before {
                    if !spec.opened.iter().any(|it| it.1 == name.1) {
                        spec.opened.push(name);
                    }
                }
            }
            // (the `let`s that it names are evaluated with it)
            let mut lets = std::mem::take(&mut spec.lets);
            let filled = (lets.iter_mut().chain(&mut spec.opened)).try_for_each(|(t, _lvl)| {
                *t = self.zonk_at_the_end(st, None, *t)?.0;
                Ok::<(), antt_terms::store::ResourceLimitExceeded>(())
            });
            if filled.is_err() {
                job.spec = Err("filling in the solved metavariables of a `let` that it names met a resource limit".to_string());
                continue;
            }
            spec.lets = lets;
            // (A variable's type only lets a face fire. One that cannot be filled in, or is still open, is left out.)
            let types = std::mem::take(&mut spec.types);
            spec.types = (types.into_iter())
                .filter_map(|(t, lvl)| {
                    let filled = self.zonk_at_the_end(st, None, t);
                    Some((filled.ok()?.0, lvl))
                })
                .filter(|&(t, _)| self.metas.undetermined_in(ts, t, true).is_none())
                .collect();
            // (what is still open stands in such a term's normal form)
            if job.asked.is_some() {
                spec.level_names = self.metas.level_names(&self.level_names);
                continue;
            }
            self.metas.came_through.set(None);
            let defined = spec.lets.iter().chain(&spec.opened);
            let open = (std::iter::once(spec.goal).chain(defined.map(|l| l.0)))
                .find_map(|t| self.metas.undetermined_in(ts, t, true));
            if let Some(m) = open {
                job.spec = Err(match self.metas.came_through.take() {
                    // (what the type SHOWS is the term's metavariable, not what that waits for)
                    Some(g) => format!(
                        "the type mentions ?{n}, which stands for a term that waits (see the note on ?{n})",
                        n = self.metas.number(g)
                    ),
                    None if m.ends_with("(a hole)") => "the type mentions another hole".to_string(),
                    None => {
                        format!(
                            "the type mentions {m}, still undetermined when the declaration ends"
                        )
                    }
                });
            }
        }
    }

    /// The last in-task step of the goals' normal-form jobs ([`NfJob`]), when the declaration's
    /// elaboration is over: fill in the metavariables solved since each hole was recorded (one
    /// solved by the application the hole stands in, a moment later, counts), and turn a job
    /// whose type still mentions an unsolved one or another hole — a fresh task knows nothing of
    /// `?k` — into the reason its normal form is not shown. The jobs for a refusal's sides
    /// ([`NfSide`]: two, or one that stands alone) are kept, unchanged, only when `refusal`, the error that ends the declaration, is
    /// the one they were made for. Last, the hover types are filled in ([`Self::fill_in_hover_types`]).
    fn finish_nf_jobs(&mut self, root: &Cx, st: &mut Reader<'_, '_>, refusal: Option<&ElabError>) {
        let ts = self.seen.terms();
        let mut jobs = std::mem::take(&mut self.nf_jobs);
        self.fill_in_the_jobs(root, st, &mut jobs);
        let goals = root.postponed.goals.take();
        if let Some(e) = refusal {
            jobs.extend(self.jobs_for_the_words_of(e));
            for (print, mut job) in self.prints_for_a_host.take() {
                if let (Some(shown), Some(side)) = (print.upgrade(), &mut job.side)
                    && let Some(at) = e.place_that_holds(&shown)
                {
                    let head = Box::new(error::HeadOf { shown, call: None });
                    side.part_of_the_goal = Some(Box::new(error::Related::HeadOf(head)));
                    side.at = at;
                    jobs.push(job);
                }
            }
        }
        if !goals.is_empty() {
            // (an editor is told at each hole too)
            let holes = self.goals.iter().filter(|_| self.record_info);
            let mut places = Vec::from_iter(refusal.iter().flat_map(|e| e.places()));
            for hole in holes.map(|g| g.span) {
                if !places.contains(&hole) {
                    places.push(hole);
                }
            }
            let seen = self.seen;
            seen.for_a_refusal_alone(|apart| {
                self.seen = apart;
                for at in places {
                    jobs.extend(self.jobs_for_the_goal_around(&goals, st, at));
                }
                self.seen = seen;
            });
        }
        // (the shortest first, and one job for the entries that have one value in one context)
        let mut hovers = root.postponed.hovers_to_compute.take().0;
        hovers.sort_by_key(|((at, _, of_a_name), ..)| (at.end - at.start, *of_a_name, at.start));
        let (seen, most) = (self.seen, if self.for_a_print() { 256 } else { 64 });
        let mut made: Map<(Val, usize), usize> = Map::default();
        for (entered, cx, ty) in hovers {
            let value = (ty, cx.identity().0);
            if !made.contains_key(&value) {
                let left = st.steps_left();
                if made.len() == most || left <= 4 * SHOWN_STEPS {
                    continue;
                }
                let at = entered.0;
                made.insert(value, jobs.len());
                seen.for_a_refusal_alone(|apart| {
                    self.seen = apart;
                    jobs.push(self.job_for_a_part(&cx, st, (ty, at), (String::new(), 0, at)));
                    self.seen = seen;
                });
            }
            (jobs[made[&value]].side.iter_mut()).for_each(|side| side.of_hovers.push(entered));
        }
        // (the jobs are run after the task, when its layer is gone)
        if let Some(lifts) = &self.unfolds {
            for job in &mut jobs {
                let mut roots = Vec::new();
                if let Ok(spec) = &mut job.spec {
                    // (a variable's type only lets a face fire: one that names such a constant is left out)
                    spec.types.retain(|&(t, _)| !lifts.named_in(ts, &[t]));
                    // (nor does it cost a side its job, below)
                    if job.side.is_some() {
                        (spec.names.variables.1).retain(|&(_, t)| !lifts.named_in(ts, &[t]));
                    }
                    crate::evacuate::Handles::each_handle(spec, &mut |t| roots.push(*t));
                }
                // (a goal that is printed again there needs the constants' names alone, which the session keeps)
                if job.asked.is_some() && lifts.named_in(ts, &roots) {
                    job.spec = Err("antt can't compute a term that contains an `unfold … in` of its own declaration. Choose the term after `in`".to_string());
                } else if lifts.named_in(ts, &roots) {
                    job.spec = Err("it mentions the constant that an `unfold … in` of this declaration stands for, and antt computes normal forms after the declaration's task, when that constant is no longer in view".to_string());
                }
            }
            // (nor is a part of a side computed there, if either side of that refusal mentions such a constant)
            let whose = |job: &NfJob| job.side.as_ref().map(|side| side.of_a_later_refusal);
            for jobs in jobs.chunk_by_mut(|a, b| whose(a) == whose(b)) {
                let mut roots = Vec::new();
                let sides = jobs.iter_mut().filter_map(|job| job.side.as_mut());
                for side in sides.filter(|side| side.part_of_the_goal.is_none()) {
                    roots.push(side.term);
                    if let Some(over) = &mut side.over {
                        crate::evacuate::Handles::each_handle(over, &mut |t| roots.push(*t));
                    }
                }
                if lifts.named_in(ts, &roots) {
                    // (nor the other side, beside one that stays as it is quoted: what is asked for would then be sought in head forms, over that side's context)
                    let mixed = (jobs.iter().filter_map(|job| job.side.as_ref())).any(|s| s.open);
                    for job in jobs {
                        if mixed {
                            job.spec = Err(String::new());
                        }
                        if let Some(side) = &mut job.side {
                            side.over = None;
                        }
                    }
                }
            }
        }
        self.nf_jobs = jobs;
        self.fill_in_hover_types(root, st);
    }

    /// Adds `note` by [`Note::joins`].
    pub(crate) fn note_once(&mut self, note: Note) {
        if note.kind == NoteKind::TacticIdleEntry {
            self.idle.now.push(note.clone());
        }
        note.joins(&mut self.notes);
    }

    /// A goal for each of `holes`, which stand in text that is never elaborated, under a cofibration that reads `shown`.
    fn list_as_unreachable(&mut self, holes: Vec<(Span, Option<String>)>, shown: &str) {
        for (span, name) in holes {
            self.goals.push(Goal {
                id: String::new(),
                span,
                name,
                context: Vec::new(),
                opened: Vec::new(),
                opened_left_out: 0,
                records: Vec::new(),
                unfolding: Vec::new(),
                cofibration: None,
                goal: None,
                boundary: Vec::new(),
                probe: None,
                unreachable: Some(shown.to_string()),
                normal_note: None,
                computed: None,
                by_shape: None,
                stated_lines: None,
                unfolded_lines: None,
                waiting: Vec::new(),
                decides: Vec::new(),
                met_before_a_stop: false,
                left_blank: false,
                counted: false,
                uses: Vec::new(),
                parts: Default::default(),
                projections: None,
                stated_from: Vec::new(),
                shows: Vec::new(),
            });
        }
    }

    /// Remember that `written` was passed over on this visit, in `cx`, because the cofibration `phi` it
    /// stands under cannot hold there.
    pub(crate) fn passed_over(
        &mut self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        phi: &Val,
        written: Written<'_>,
    ) {
        if self.text_key(written).is_none() {
            return;
        }
        let under_a_face = "this stands under a face or hypothesis";
        let empty = "the empty system `[ ]` stands for it";
        let instead = "write `[ ]` instead (in parentheses where it is an argument)";
        let (texts, alone, stands, becomes, remedy): (&[TmRef], bool, &str, &str, &str) =
            match &written {
                Written::Term(e) => (
                    std::slice::from_ref(e),
                    true,
                    under_a_face,
                    empty,
                    "write `[ ]` instead, or, if this is the body of a tube or of a system's component, delete that tube or component",
                ),
                Written::InAV(e) => (
                    std::slice::from_ref(e),
                    true,
                    "this part of a V form stands under `r = 0`, where `r` is the form's dimension, a face",
                    empty,
                    instead,
                ),
                Written::AtAPartialType(e) => (
                    std::slice::from_ref(e),
                    true,
                    "this is expected at a partial type `[φ] → …`, so it stands under `φ`, a hypothesis",
                    empty,
                    instead,
                ),
                Written::Section(e) => (
                    std::slice::from_ref(e),
                    false,
                    "the type expected here has a hypothesis `[φ]`; after it this operator section stands under `φ`, a hypothesis",
                    empty,
                    "write a λ instead of the section, with `[ ]` for its body from that hypothesis on",
                ),
                Written::TermsAnd(ts, more) => match more {
                    More::Binders => (
                        ts,
                        false,
                        under_a_face,
                        "the empty system `[ ]` stands for it and for the λ's binders after that hypothesis",
                        "delete those binders and write `[ ]` for the body",
                    ),
                    More::Patterns(block) => (
                        ts,
                        false,
                        under_a_face,
                        match block {
                            None => {
                                "the empty system `[ ]` stands for it and for the clause's patterns after that hypothesis"
                            }
                            Some(_) => {
                                "the empty system `[ ]` stands for it and for the clause's patterns after that hypothesis, and the clause's `where` block is not checked there"
                            }
                        },
                        "delete those patterns and write `[ ]` for the body",
                    ),
                    More::Telescope => (
                        ts,
                        false,
                        under_a_face,
                        "one empty system `[ ]` stands for everything after that hypothesis",
                        "write one `[ ]` for all of it, as in `[ φ ] → [ ]`",
                    ),
                },
                Written::TubeInAFace(e, _) => (
                    std::slice::from_ref(e),
                    false,
                    "this tube in a constructor's face has a cofibration",
                    "the face is read without the tube",
                    "remove the tube, or correct its cofibration",
                ),
            };
        // (`[ ]` is what stands there anyway: nothing to tell)
        if alone && matches!(self.ast.get(texts[0]), ast::Tm::Sys(faces) if faces.is_empty()) {
            return;
        }
        let at = match written {
            Written::TubeInAFace(_, cofibration) => cofibration,
            _ => self.span(texts[0]),
        };
        // (printed as read back, not through `show_val`: it may never be shown, and a cofibration
        // has nothing for display tidying to compute)
        let shown = {
            // (a note holds strings)
            let t = st.quote_cof(cx.k.q(), *phi);
            self.show_tm(cx, st, t).print().into_text()
        };
        // (Of a tube in a face the assumptions are not told: in the `x ≡ y` spelling the face's equation is on a dimension
        // that the author never named.)
        let in_a_face = matches!(written, Written::TubeInAFace(..));
        let (ts, depth) = (self.terms(), cx.lvl().0);
        let all = cx
            .assumed
            .iter()
            .map(|&(face, at)| crate::elab::termmap::shifted(ts, face, 0, depth - at));
        let all = all.reduce(|a, b| ts.add(Tm::CofAnd(a, b)));
        let assumed =
            (all.filter(|_| !in_a_face)).map(|t| as_written(&self.show_tm(cx, st, t).print()));
        self.dead.push(DeadText {
            at,
            stands,
            becomes,
            remedy,
            shown,
            assumed,
        });
    }

    fn text_key(&self, written: Written<'_>) -> Option<TextKey> {
        let first = match written {
            Written::Term(e)
            | Written::InAV(e)
            | Written::AtAPartialType(e)
            | Written::Section(e)
            | Written::TubeInAFace(e, _) => e,
            Written::TermsAnd(ts, _) => ts[0],
        };
        Some(TextKey(std::ptr::from_ref(self.ast) as usize, first))
    }

    /// Whether hover information is being recorded here: the session asked for it
    /// (`record_info`).
    pub(crate) fn recording(&self) -> bool {
        self.record_info
    }

    /// Record that the projection `.f` whose label is the token `label` names field `k` of `record`, for the editor
    /// (under [`Elab::record_info`] or [`Elab::record_projections`]; not where a repeat binder's shared type is elaborated again).
    pub(crate) fn note_projection(
        &mut self,
        label: TokIx,
        record: antt_terms::syntax::RecordId,
        k: usize,
    ) {
        self.note_field(label, record, k, InfoKind::Projection);
    }

    /// [`Self::note_projection`] for the label of a record term, `record { f = e }`'s `f`.
    pub(crate) fn note_label(
        &mut self,
        label: TokIx,
        record: antt_terms::syntax::RecordId,
        k: usize,
    ) {
        self.note_field(label, record, k, InfoKind::Label);
    }

    fn note_field(
        &mut self,
        label: TokIx,
        record: antt_terms::syntax::RecordId,
        k: usize,
        kind: InfoKind,
    ) {
        if !(self.record_info || self.record_projections) {
            return;
        }
        let Some(field) = self.seen.field_row(record, k as u32) else {
            return;
        };
        // (a field whose projection function was refused has no item to be known by)
        let of @ KernelRef::Field(_) = self.seen.row(field).kernel else {
            return;
        };
        let of = Named::Item(of);
        let At { span, about } = self.name_at(label);
        self.info.push(Info {
            span,
            about,
            kind,
            ty: String::new(),
            names: vec![NameIn { at: 0..0, of }],
            cut: None,
            run: None,
        });
    }

    /// Record `words` for what stands at `at`, which has no type to print: a sort that lies in no universe, a tactic's account of its call. `run`: [`Info::run`].
    pub(crate) fn note_words(&mut self, at: At, words: &str, run: Option<Run>) {
        let At { span, about } = at;
        if self.recording() {
            self.info.push(Info {
                span,
                about,
                kind: InfoKind::Checked,
                ty: words.to_string(),
                names: Vec::new(),
                cut: None,
                run,
            });
        }
    }

    /// Record, for hover at the token `tok` that binds a variable of `cx`, the variable's type as `cx` has it: what a
    /// use of it there shows. A type is printed with the metavariables solved so far, so a caller whose binder can
    /// be bound at an undetermined type calls this after it has elaborated the binder's scope. A `_` is such a token too. The type names the `let`s above the binder alone.
    pub(crate) fn note_binder(&mut self, cx: &Cx, st: &mut Reader<'_, '_>, tok: TokIx) {
        let id = self.binder_id(tok);
        if self.recording()
            && !id.is_inserted()
            && cx.slot(id).is_some()
            && let Some((index, ty)) = cx.local(st, id)
        {
            let level = cx.lvl().0 - 1 - index.0;
            self.note_node_below(cx, st, self.name_at(tok), ty, InfoKind::Name, level);
        }
    }

    /// Warns of a pattern's variable at this data type, if its name calls for that.
    fn warns_at_a_data_type(&mut self, tok: TokIx, sort: SortRef, bound_in: BoundIn) {
        let in_a_match = matches!(bound_in, BoundIn::AMatch);
        match self.constructor_of_the_sort_like(tok, sort, in_a_match) {
            Some(like) => self.warns_of_a_variable(None, tok, like, bound_in),
            None if in_a_match => self.a_capital_binds_at(tok, sort),
            None => {}
        }
    }

    /// The warning at `tok`, by what [`Self::constructor_spelled_like`] found.
    fn warns_of_a_variable(
        &mut self,
        cx: Option<&Cx>,
        tok: TokIx,
        (sort, near, c): (SortRef, Option<String>, GlobalId),
        bound_in: BoundIn,
    ) {
        let name = self.text(tok);
        let written = || {
            crate::elab::shows::matches_sem::forms::constructor_to_write(
                self.seen,
                &self.place(),
                c,
            )
        };
        // (the type as it can be written at this place: the advice is to write the constructor behind it)
        let Some(data) = self.data_read(sort.data) else {
            return;
        };
        let ty = self.stated(cx, &data.sorts[sort.sort as usize].name);
        let note = match bound_in {
            _ if let Some(near) = near => crate::report::near_a_constructor_note(
                name,
                ty.as_str(),
                &near,
                written().as_deref(),
            ),
            // (behind a mark nothing can be written; a module may still pass the constructor itself on)
            _ if ty.is_a_mark() => crate::report::like_a_constructor_note_out_of_reach(
                name,
                ty.as_str(),
                written().as_deref(),
                matches!(bound_in, BoundIn::ATupleOfNames),
            ),
            BoundIn::AMatch => crate::report::like_a_constructor_note(name, ty.as_str()),
            BoundIn::ATupleOfNames => {
                crate::report::like_a_constructor_note_in_a_tuple(name, ty.as_str())
            }
        };
        let at = self.name_at(tok).span;
        self.note_once(Note::new(at, NoteKind::VariableLikeAConstructor, note));
    }

    /// Warns of an unused variable of two characters or more that begins with a Latin capital, if every constructor of its type does too and one has no explicit field.
    fn a_capital_binds_at(&mut self, tok: TokIx, sort: SortRef) {
        let (name, directory) = (self.text(tok), self.seen.directory());
        if name.starts_with(|c: char| c.is_ascii_uppercase())
            && self.toks.generated(tok).is_none_or(|(_, made)| made.given)
            && (directory.global_of_sort(sort)).is_some_and(|row| directory.all_capitals(row, name))
            && self.may_be_a_misspelling(tok)
            && let Some(data) = self.data_read(sort.data)
        {
            let ty = self.stated(None, &data.sorts[sort.sort as usize].name);
            let note = crate::report::capital_as_a_constructor_note(name, ty.as_str());
            let at = self.name_at(tok).span;
            self.note_once(Note::new(at, NoteKind::VariableLikeAConstructor, note));
        }
    }

    /// The data type, the constructor's name if it is only near (asked only if `or_near`), and the constructor.
    pub(crate) fn constructor_spelled_like(
        &self,
        st: &Reader<'_, '_>,
        tok: TokIx,
        ty: Val,
        or_near: bool,
    ) -> Option<(SortRef, Option<String>, GlobalId)> {
        self.constructor_of_the_sort_like(tok, self.data_type_seen(st, ty)?, or_near)
    }

    fn constructor_of_the_sort_like(
        &self,
        tok: TokIx,
        sort: SortRef,
        or_near: bool,
    ) -> Option<(SortRef, Option<String>, GlobalId)> {
        let name = self.text(tok);
        if name == "_" || (self.toks.generated(tok)).is_some_and(|(_, made)| !made.given) {
            return None;
        }
        let directory = self.seen.directory();
        let row = directory.global_of_sort(sort)?;
        if let Some(c) = directory.constructor_named(row, name) {
            return Some((sort, None, c));
        }
        let (near, c) = or_near.then(|| directory.bare_constructor_near(row, name))??;
        (self.may_be_a_misspelling(tok)).then_some((sort, Some(near), c))
    }

    /// Whether the pattern's variable `tok` may have been meant as a constructor of another spelling.
    fn may_be_a_misspelling(&self, tok: TokIx) -> bool {
        // (in `{x}`, short for `{x = x}`, the name is the signature's, so it is no misspelling)
        use crate::token::{Rw, TokKind as K};
        let name = self.text(tok);
        let a_pun = match self.toks.toks.get(..tok.ix()).unwrap_or_default() {
            [.., open, label, eq] if eq.kind == K::Rw(Rw::Eq) => {
                open.kind.opens_bracket()
                    && self.text(TokIx(tok.0 - 2)) == name
                    && label.kind == K::Name
            }
            [.., open] => matches!(open.kind, K::LBrace | K::LInstance),
            [] => false,
        };
        // (a variable that the text goes on to use was meant as one: `zeros`, `zero'`)
        !a_pun
            && !([&self.ast].into_iter().chain(&self.where_arenas))
                .chain(&self.arenas)
                .any(|ast| ast.names_the_variable(self.binder_id(tok)))
    }

    /// The sort that the type `ty` is an application of, as far as LOOKING tells: nothing is computed, so no step or toil is spent, and an admitted
    /// text cannot come to a limit by it. A data type at sight is seen ([`at_sight`]). So is one behind definitions that have a body, an `abbrev`
    /// above all: each is replaced by the head of its body, past the λs of its parameters (with a typed one's annotation) and the arguments of an application, with no
    /// substitution, for a few links. Each link lists a read of that body. Not seen: a type that a computation has to produce; an abbreviation
    /// whose body's head is its own parameter (`Same A = A`) or a `let`; a sealed definition, also where an `unfolding` line unfolds it.
    fn data_type_seen(&self, st: &Reader<'_, '_>, ty: Val) -> Option<SortRef> {
        let d = match at_sight(st, ty) {
            AtSight::Data(sort) => return Some(sort),
            AtSight::Folded(d) => d,
            AtSight::Other => return None,
        };
        match self.terms().get(self.head_behind(d)?) {
            Tm::DataTy(sort, _) => Some(sort),
            _ => None,
        }
    }

    /// The head of the body of `d`, through further definitions, as [`Self::data_type_seen`] looks for it.
    fn head_behind(&self, mut d: antt_terms::syntax::DefId) -> Option<TmId> {
        const LINKS: usize = 8;
        let terms = self.terms();
        for _ in 0..LINKS {
            let mut head = self.seen.def_body_alone_read(d)?.term()?;
            loop {
                head = match terms.get(head) {
                    Tm::Lam(_, t) | Tm::App(t, _) | Tm::The(_, t) => t,
                    // (a typed parameter's annotation, which is kept under its λ)
                    Tm::Let(_, _, _, t) if termmap::keeps_an_annotation(terms, head) => t,
                    _ => break,
                };
            }
            match terms.get(head) {
                Tm::Def(next, _) => d = next,
                _ => return Some(head),
            }
        }
        None
    }

    /// If looking shows that `ty` is a record type: of each field a type whose head alone says something, or `None` if the text may not name the field. It is the declared type, or the
    /// argument of `ty` where that is a parameter.
    pub(crate) fn fields_that_can_be_named(&self, ty: TmId) -> Option<Vec<Option<TmId>>> {
        let terms = self.terms();
        // (the last argument first, as a declaration's indices count its parameters)
        let (mut head, mut given) = (ty, Vec::new());
        while let Tm::App(f, a) = terms.get(head) {
            given.push(a);
            head = f;
        }
        if let Tm::Def(d, _) = terms.get(head) {
            (head, given) = (self.head_behind(d)?, Vec::new());
        }
        let (fields, declared) = match terms.get(head) {
            Tm::RecTy(fields) => (fields, None),
            Tm::RecordTy(id, _) => (self.record_read(id)?.fields, Some(id)),
            _ => return None,
        };
        let hidden = |k| declared.is_some_and(|id| self.field_is_hidden(id, k));
        let of = |k: usize| {
            let ty = terms.field(fields, k).1;
            let Tm::Var(i) = terms.get(ty) else { return ty };
            let parameter = (i.0 as usize).checked_sub(k).and_then(|p| given.get(p));
            parameter.copied().unwrap_or(ty)
        };
        Some(
            (0..fields.len())
                .map(|k| (!hidden(k)).then(|| of(k)))
                .collect(),
        )
    }

    /// The printer and the copier for a hover's type, which stop at `cap` bytes. `shared`: the type has [`shared_parts`]' `let`s.
    fn hover_pens(&self, cap: usize, shared: bool) -> Pens<'a> {
        let levels = self.metas.level_names(&self.level_names);
        #[expect(
            clippy::disallowed_methods,
            reason = "a hover's text, made only for a group whose types are recorded, which leaves no record"
        )]
        let printer = (self.seen.printer().with_level_names(levels.clone()))
            .numbering_the_metavariables(self.metas.numbers());
        let place = self.hover_place();
        #[expect(
            clippy::disallowed_methods,
            reason = "as the printer above: for the same text"
        )]
        let copier = (self.seen.at_place(self.seen.copier(), &place)).with_level_names(levels);
        let pens = Pens {
            printer,
            copier: match shared {
                true => copier.leaving_the_types_of_lets_to_antt(),
                false => copier,
            },
        };
        pens.with_output_cap(cap)
    }

    /// [`Pens::hover_text`] of `t` within [`Self::hover_cap`], and the bound that cut it. A text that passes the display's cap is given with its shared parts bound once
    /// ([`shared_parts`]), if it is then whole. The third result says whether it was.
    fn hover_text(
        &self,
        scope: &mut crate::live_scope::LiveScope<'_>,
        (depth, t): (u32, TmId),
        (at_sight, reader): (&TypesAtSight, Option<&dyn antt_text::copy::Reader>),
    ) -> ((String, Noted, bool), Option<crate::report::CutBy>, bool) {
        let (ts, (cap, by), display) = (self.terms(), self.hover_cap(), crate::report::PRINT_CAP);
        let mut within = |cap, it| {
            let pens = self.hover_pens(cap, it != t);
            let copier = pens.copier.asking(reader);
            Pens { copier, ..pens }.hover_text(scope, ts, (depth, it), at_sight)
        };
        let is_cut = |it: &(String, _, _)| it.0.ends_with(antt_text::print::CUT_MARKER);
        let short = within(display, t);
        if !is_cut(&short) {
            return (short, None, false);
        }
        let shared = shared_parts::bound_once(self.seen, t).map(|t| within(cap, t));
        if let Some(whole) = shared.filter(|it| !is_cut(it)) {
            return (whole, None, true);
        }
        let long = if cap == display {
            short
        } else {
            within(cap, t)
        };
        let cut = is_cut(&long).then_some(by);
        (long, cut, false)
    }

    /// Whether a hover's type, which the rule prints as `text`, is read back. Where all of a file's types are recorded, only one that writes an argument in braces is, or in `⦃ ⦄` if a place is asked for.
    fn is_read_back(&self, text: &str) -> bool {
        let an_argument = |(at, brace): (usize, &str)| {
            let mut words = text[at + brace.len()..].split_whitespace();
            words.nth(1) == Some("=") && !text[..at].ends_with("record ")
        };
        let opens = |c| c == '{' || c == '⦃' && matches!(self.gathers, Gather::Types(_));
        self.seen.types_within().is_some() || text.match_indices(opens).any(an_argument)
    }

    /// The place at which a hover's type is printed: the declaration's, with the bodies that its run has read. A hover's type may be printed twice, and what the telling
    /// reads grows between the two. It is not weighed against the folded form: a text that comes out long is cut, and says so ([`Info::cut`]), which is no ground to write `‹private m.f›` for
    /// what can be shown unfolded.
    fn hover_place(&self) -> Place {
        Place {
            read: self.read_in_the_run.clone(),
            untried: true,
            supposes: false,
            ..self.place()
        }
    }

    /// The bound at which a hover's type stops, in bytes, and whose bound it is. A hover that a person reads
    /// shows at most what a message quotes of a type: the display's cap, [`crate::report::PRINT_CAP`]. For a program
    /// ([`Self::whole_types`]) it is the least of [`crate::report::DATA_CAP`], what is left of the file's room and the
    /// caller's own limit, and in no case less than the display's cap.
    fn hover_cap(&self) -> (usize, crate::report::CutBy) {
        use crate::report::{CutBy, DATA_CAP, PRINT_CAP};
        match &self.whole_types {
            None => (PRINT_CAP, CutBy::Display),
            // (the printer writes a space where it stops: one byte less, and the text keeps the bound)
            Some(room) => ([(DATA_CAP, CutBy::Type), (room.left(), CutBy::Answer)].into_iter())
                .chain(room.limit.map(|bytes| (bytes, CutBy::Caller)))
                .map(|(bytes, by)| (bytes.saturating_sub(1).max(PRINT_CAP), by))
                .min_by_key(|(bytes, _)| *bytes)
                .expect("two bounds at the least"),
        }
    }

    /// A hover's type of `bytes` bytes has been printed: it comes off the room for whole types, if there is one.
    fn hover_printed(&self, bytes: usize) {
        if let Some(room) = &self.whole_types {
            room.set_left(room.left().saturating_sub(bytes));
        }
    }

    /// A hover's type of `bytes` bytes is kept no longer: they go back to the room for whole types.
    fn hover_dropped(&self, bytes: usize) {
        if let Some(room) = &self.whole_types {
            room.set_left(room.left().saturating_add(bytes));
        }
    }

    /// When the declaration's elaboration is over: each hover type whose text showed a metavariable when it was
    /// printed is printed again with what has been solved since filled in, as a goal's type is
    /// ([`Self::finish_nf_jobs`]). It is printed by the names that its context had at the first printing: the steps that
    /// the live names took are taken again, on a scope of their own ([`LiveStep`]), and each type is printed where
    /// it was printed among them. A resource limit met here ends the recording run, as one met at a first printing
    /// does: the session then elaborates the declaration again without recording.
    fn fill_in_hover_types(&mut self, root: &Cx, st: &mut Reader<'_, '_>) {
        let early = std::mem::take(&mut self.printed_early);
        let mut places = root.postponed.hovers.take();
        let live = (self.live_names.take()).and_then(|(names, lets)| Some((names.steps?, lets)));
        let (Some((steps, first_lets)), false) = (live, early.is_empty()) else {
            return;
        };
        let ts = self.seen.terms();
        let mut lets = meta::LiveLets::sharing(&root.postponed.readings);
        let (mut again, here) = (Again::default(), self.brought_here());
        let is_long = |a: &str, b: &str| a.len().max(b.len()) > crate::report::PRINT_CAP;
        let readings = read_again::Shared::default();
        // (the readings of a text that is read in several cases are joined by their texts, which are the rule's)
        let mut cases: Map<_, Set<_>> = Map::default();
        for it in &self.info {
            let case = it.run.map(|run| (run.copy, run.branch));
            cases.entry((it.span, it.about)).or_default().insert(case);
        }
        // (by the place and the rule's text)
        let mut read_before: Map<_, _> = Map::default();
        let opened = self.amb.opened_in_a_guest.clone();
        for step in steps {
            let Some(n) = again.take(step, self.seen, &here) else {
                continue;
            };
            let e = &early[n];
            self.amb.opened_in_a_guest.clone_from(&e.opened);
            let Some(first) = self.info.get(e.info).filter(|i| i.span == e.span) else {
                continue;
            };
            if !e.open && e.to_read.is_none() {
                // (a sample that only a build with debug assertions keeps: it is printed again as it is and held to
                // the first printing, which stays in `info`. If either printing is cut or long the two are not compared:
                // they may have had different bounds.)
                let ((text, noted, _), cut, _) =
                    self.hover_text(again.scope(), (e.depth, e.ty), (&e.at_sight, None));
                debug_assert!(
                    first.cut.is_some()
                        || cut.is_some()
                        || is_long(&first.ty, &text)
                        || (text == first.ty && names_in(noted, &e.reach) == first.names),
                    "the second printing's text or names drifted from the first's: {text:?}, first {:?}",
                    first.ty
                );
                continue;
            }
            // (the first text goes: its bytes are room again)
            self.hover_dropped(first.ty.len());
            // The values are read back anew, now that more is solved: so what a solution holds is read as all else in a hover's type is, through the names that no
            // text can write ([`Self::read_back_for_a_hover`]). A solution's term holds their calls as they were made. If that takes too many steps, the solutions are put
            // into the first term.
            let place = places.remove(&(n as u32));
            let anew = place.as_ref().filter(|_| e.open).and_then(|k| {
                lets.follow(&first_lets, e.lets.1, st);
                let named = (&lets, &*again.scope(), &*e.reach.display, e.lets.0);
                let read = self.read_back_the_arrows(k, st, &e.from, named)?;
                let fit = a_hover_names(again.scope(), &e.reach.display, e.lets.0);
                Some((lets.as_written).named_in((ts, &self.metas), st, (read, e.depth), &fit))
            });
            // (The zonk is counted in the task's steps, as a goal's is. The term is printed and dropped, so shared parts are kept shared: written out as a
            // tree, a solution can take the run to the task's limit, which costs the declaration all its types.)
            let ty = self.metas.zonk_to_show(ts, st, anew.unwrap_or(e.ty));
            let at = (e.place.as_ref(), &*again.scope());
            let ty = self.as_a_hover_writes(st, at, (e.depth, ty));
            let at_sight = (place.as_ref().filter(|_| ty != e.ty))
                .map(|k| types_at_sight(k, st, &[ty], e.depth));
            let at_sight = at_sight.as_ref().unwrap_or(&e.at_sight);
            let mut shown = self.hover_text(again.scope(), (e.depth, ty), (at_sight, None));
            let one_case = cases[&(e.span, self.info[e.info].about)].len() == 1;
            let whole = shown.1.is_none() && !shown.0.2;
            let reads = one_case && whole && self.is_read_back(&shown.0.0);
            let there = e.to_read.as_ref().filter(|_| reads);
            let known = there.map(|it| (it.key(), shown.0.0.clone()));
            if let Some(read) = known.as_ref().and_then(|it| read_before.get(it)) {
                shown.clone_from(read);
            } else if let (Some(k), Some(there), Some(left)) =
                (place, there, readings.left.get().checked_sub(1))
            {
                readings.left.set(left);
                let Reach { surface, display } = e.reach.clone();
                let cx = Cx {
                    k,
                    surface,
                    display,
                    ..root.clone()
                };
                if let Some(around) = self.around_a_hover((&cx, st), (there, &readings), ty) {
                    let levels = self.metas.level_names(&self.level_names);
                    let symbols = there.symbols.clone();
                    let place = Place {
                        symbols,
                        ..self.hover_place()
                    };
                    let at = (place, levels);
                    let reader = read_again::ReadsAgain::new((self.seen, &readings), around, at);
                    shown =
                        self.hover_text(again.scope(), (e.depth, ty), (at_sight, Some(&reader)));
                }
                read_before.extend(known.map(|it| (it, shown.clone())));
            }
            let ((text, noted, _), cut, _) = shown;
            self.hover_printed(text.len());
            let i = &mut self.info[e.info];
            // (if either printing is cut or long the two are not compared: they may have had different bounds)
            debug_assert!(
                ty != e.ty
                    || reads
                    || text == i.ty
                    || i.cut.is_some()
                    || cut.is_some()
                    || is_long(&i.ty, &text),
                "the names of the second printing drifted from the first's: {text:?}, first {:?}",
                i.ty
            );
            i.cut = cut;
            i.ty = text;
            i.names = names_in(noted, &e.reach);
        }
        self.amb.opened_in_a_guest = opened;
    }

    /// Records the job that computes `t : ty`, which stands at `at`, if that may be the term whose normal form is asked for. It is recorded as a goal is, so that it
    /// has the names, and the calls as written, that a goal would have there.
    #[inline(never)]
    pub(super) fn note_term(
        &mut self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        At { span, about }: At,
        (t, ty): (TmId, Val),
    ) {
        let Some(asked) = (self.seen.normal_form_of()).filter(|_| self.recording()) else {
            return;
        };
        let Some(rank) = asked.rank(span) else {
            return;
        };
        let mut noted = self.nf_jobs.iter().filter_map(|job| job.asked.as_ref());
        if noted.any(|it| asked.rank(it.info.span) < Some(rank)) {
            return;
        }
        let ts = self.terms();
        let spec = match view_unless_defined(st, ty) {
            View::IType | View::CofType | View::PrfType(_) => {
                Err("a dimension or a cofibration has nothing to compute".to_string())
            }
            _ => {
                let ty = (ty != Val::NONE).then(|| read_back_to_show(&cx.k, st, ty, &[]));
                let ty = ty.flatten().unwrap_or_else(|| ts.add(Tm::Prf));
                let both = [(ts.name("0"), t), (ts.name("1"), ty)];
                let both = cx.k.eval(st, ts.add(Tm::Rec(ts.fields(&both))));
                let shown = self.showing_what_is_not_found_again(cx, st, |el, st| {
                    cx.show_goal(st, el, Some(both), &[], span)
                });
                let mut written = WrittenHere::of_a_goal(cx.k.env());
                written.keep_the_place(cx);
                let kept = (cx.place_in_a_leaf(), written);
                self.places_of_goals.insert(self.nf_jobs.len(), kept);
                match shown.goal_tm {
                    Some(both) => cx.job_of_a_goal(st, self, both, shown.names, true, &shown.lets),
                    None => Err("the term is too large to write out here. Make it a definition, and ask for that".to_string()),
                }
            }
        };
        let info = Info {
            span,
            about,
            kind: InfoKind::NormalForm,
            ty: String::new(),
            names: Vec::new(),
            cut: None,
            run: Some(self.run_in(cx, st)),
        };
        self.nf_jobs.push(NfJob {
            goal: usize::MAX,
            spec,
            record: None,
            reprint: None,
            side: None,
            fields: Vec::new(),
            lines: Vec::new(),
            paths: false,
            asked: Some(TermNoted {
                info,
                filled_in: false,
            }),
        });
    }

    /// Notes a node, naming no `let` from the level `below` on.
    fn note_node_below(
        &mut self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        at: At,
        ty: Val,
        kind: InfoKind,
        below: u32,
    ) {
        if !self.recording() {
            return;
        }
        if let Val::NONE = ty {
            let At { span, about } = at;
            self.info.push(Info {
                span,
                about,
                kind,
                ty: "(a pretype)".to_string(),
                names: Vec::new(),
                cut: None,
                run: Some(self.run_in(cx, st)),
            });
            return;
        }
        // (Without a bound one type can take the recording run to the task's limit, which costs the declaration all its types.)
        self.note_the_arrows(cx, st, [at], &[ty], kind, below);
    }

    /// `ty`, a type or a part of one that a hover is to show, read back as the graph that it is in memory ([`read_back_a_graph_to_show`]). A call, a stuck
    /// value or a type that is shared is written once, and the print shows the type as far as its cap goes. So whatever walks the term must remember the nodes that it
    /// has met, or stop at a bound of its own.
    /// The call of a definition whose name no text of this module can write ([`seen::Seen::is_written_nowhere_here`]) is read through: what is written is what the evaluator
    /// makes of it, `6` for `lower (6 ∷ []) 7 7`, or the eliminator that it is stuck at. The printer would unfold such a call too, but on terms, where
    /// it computes nothing that stands behind a name that can be written. Such a call is not written once if it comes to a constructor, a record or a λ, so a small
    /// call can read as a tree of any size: this reading has a grant of its own ([`Self::through_grant`]), past which the type is read again with the calls left folded.
    /// `None` if the graph takes more steps than the hover's cap allows: as many for each byte as a term that a message shows gets ([`SHOWN_STEPS`] for
    /// [`crate::report::SHOWN_CAP`]). `lets` are shown by their names.
    fn read_back_for_a_hover(
        &self,
        k: &KCxt,
        st: &mut Reader<'_, '_>,
        ty: Val,
        lets: Option<LetsHere<'_>>,
    ) -> Option<TmId> {
        let known = std::cell::RefCell::new(crate::hash::Map::<DefId, bool>::default());
        let some = std::cell::Cell::new(false);
        let through = |d: DefId| {
            let through = *(known.borrow_mut().entry(d)).or_insert_with(|| {
                self.seen.numbered_by_antt(d) || self.seen.is_written_nowhere_here(d)
            });
            some.set(some.get() || through);
            through
        };
        // (What such a call unfolds to may be too large to write out where the call is not: `slow 22`, or the top of a tower in which each names the one below twice.)
        let steps = self.hover_steps();
        let Some(granted) = self.through_grant().map(|granted| granted.min(steps)) else {
            return read_back_a_graph_to_show(k, st, ty, &[], (None, lets), steps);
        };
        let began = st.steps();
        let read = read_back_a_graph_to_show(k, st, ty, &[], (Some(&through), lets), granted);
        if read.is_some() || (!some.get() && granted == steps) {
            return read;
        }
        if some.get() {
            // (A read-back goes few steps past its grant. The evaluation that a call asks for is not held to it.)
            let dear = st.steps() - began > 4 * granted;
            let lost = self.through_lost.get().saturating_add(1);
            self.through_lost.set(if dear { u32::MAX } else { lost });
        }
        read_back_a_graph_to_show(k, st, ty, &[], (None, lets), steps)
    }

    /// What the reading of a hover's type with calls read through is granted, in steps ([`Self::read_back_for_a_hover`]): what a term in a message gets, whatever the hover's
    /// cap, since past it the type is read again. And less once some hovers of the declaration have lost that, as for the lines of a goal's context ([`LINE_GRANTS`]): a proof may
    /// have thousands of hovers over one such call. `None`, so that no call is read through any more, once a call of the declaration has been dear to compute: nothing
    /// bounds an evaluation but the task's limit, past which the declaration shows no types.
    fn through_grant(&self) -> Option<u64> {
        let lost = self.through_lost.get();
        Some(
            LINE_GRANTS[match lost {
                u32::MAX => return None,
                _ if lost < MOST_TOO_LARGE_IN_ALL => 0,
                _ if lost < MOST_TOO_LARGE_IN_ALL + MOST_AT_A_SIXTEENTH => 1,
                _ => 2,
            }],
        )
    }

    /// The type `A₀ → … → B`, `pieces` being `A₀`, …, `B`, values of the context `k`: each is read back there ([`Self::read_back_for_a_hover`]), and stands under the arrows
    /// before it, which bind nothing. `None`: a piece is too large to write out. It names those of `lets` below the level `below` that a goal at the place would name ([`Cx::lets_to_show`]).
    fn read_back_the_arrows(
        &self,
        k: &KCxt,
        st: &mut Reader<'_, '_>,
        pieces: &[Val],
        (lets, names, display, below): (
            &meta::LiveLets,
            &crate::live_scope::LiveScope<'_>,
            &Display,
            u32,
        ),
    ) -> Option<TmId> {
        let fit = a_hover_names(names, display, below);
        let lets = (lets.table()).map(|lets| LetsHere { lets, fit: &fit });
        let ts = self.terms();
        let mut shown = None;
        for (arrows, piece) in pieces.iter().enumerate().rev() {
            let mut piece = self.read_back_for_a_hover(k, st, *piece, lets)?;
            if shown_as_variables::some_argument_projects(ts, &[piece]) {
                let type_of = |st: &mut Reader<'_, '_>, r| {
                    let (spent, began) = (&self.types_read_for_hovers, st.steps());
                    (spent.get() < self.seen.max_steps() / 16).then_some(())?;
                    let most = shown_as_variables::MOST_NODES_OF_A_TYPE;
                    let ty = (k.infer(st, r).ok()).and_then(|ty| {
                        read_back_a_graph_to_show(k, st, ty, &[], (None, lets), most)
                    });
                    spent.update(|it| it + (st.steps() - began));
                    Some(self.metas.zonk_to_show(ts, st, ty?))
                };
                piece = self.metas.zonk_to_show(ts, st, piece);
                piece = shown_as_variables::Hovered::new(self.seen, &type_of).shown(st, piece, 0);
            }
            // (a piece is a graph)
            let piece = termmap::shift_a_graph(ts, st, piece, arrows as u32);
            shown = Some(match shown {
                None => piece,
                Some(rest) => ts.add(Tm::Pi(ts.name("_"), piece, rest)),
            });
        }
        shown
    }

    /// [`Self::note_node_below`] of the type `A₀ → … → B` ([`Self::read_back_the_arrows`]), at each of `ats`.
    pub(crate) fn note_the_arrows(
        &mut self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        ats: impl IntoIterator<Item = At>,
        pieces: &[Val],
        kind: InfoKind,
        below: u32,
    ) {
        if !self.recording() {
            return;
        }
        let within = self.seen.types_within();
        let inside =
            |at: &At| within.is_none_or(|it| it.start <= at.span.start && at.span.end <= it.end);
        let ats = Vec::from_iter(ats.into_iter().filter(inside));
        if ats.is_empty() {
            return;
        }
        let is_a_name = |at: &At| match at.about {
            About::Node(_, e) => {
                use crate::ast::Tm::{Head, Proj, ProjN};
                matches!(self.ast.get(e), Head(_) | Proj(..) | ProjN(..))
            }
            _ => true,
        };
        let in_a_print = self.for_a_print() && self.seen.computed_types();
        if let [ty] = pieces
            && (within.is_some() || in_a_print && ats.iter().all(is_a_name))
        {
            // (a fresh `postponed`)
            let postponed = Rc::default();
            let apart = Cx {
                postponed,
                ..cx.clone()
            };
            let (all, places) = &mut *cx.postponed.hovers_to_compute.borrow_mut();
            for at in &ats {
                let entered = (at.span, at.about, kind == InfoKind::Name);
                let it = (entered, apart.clone(), *ty);
                match *places.entry(entered).or_insert(all.len()) {
                    new if new == all.len() => all.push(it),
                    had => all[had] = it,
                }
            }
        }
        // the names that the context displays, and its `let`s — kept live from the previous
        // node's context rather than settled anew (one print per node: settling the whole
        // context each time was quadratic in the nesting)
        let mut live = self.live_names.take().unwrap_or_else(|| {
            let levels = self.metas.level_names(&self.level_names);
            let names = LiveNames::new(levels, self.seen, self.brought_here(), Some(Vec::new()));
            (names, meta::LiveLets::sharing(&cx.postponed.readings))
        });
        live.0.sync(cx, st, self);
        // (put back before a step is counted: a tactic may catch the end of its steps and go on)
        let (names, lets) = self.live_names.insert(live);
        lets.move_to(&cx.k, st, &names.lets, names.same_lets);
        names.same_lets = names.lets.len();
        // (to depth 300, as the names are checked: it is a pass over the context)
        debug_assert!(
            cx.lvl().0 > 300 || lets.held().eq(cx.written_lets(st)),
            "the live table of `let`s drifted from the context"
        );
        let (names, lets) = self.live_names.as_ref().expect("put back above");
        let named = (lets, &names.scope, &*cx.display, below);
        let shown = self.read_back_the_arrows(&cx.k, st, pieces, named);
        let (names, lets) = self.live_names.as_mut().expect("put back above");
        let shown = shown.map(|t| {
            let (by, fit) = (
                (self.seen.terms(), &self.metas),
                a_hover_names(&names.scope, &cx.display, below),
            );
            lets.as_written.named_in(by, st, (t, cx.lvl().0), &fit)
        });
        for at in ats {
            match shown {
                Some(t) => self.note_node_at(cx, st, at, (t, pieces), kind, below),
                None => self.note_a_type_not_shown(at, kind, self.run_in(cx, st)),
            }
        }
    }

    /// [`Info::run`], in `cx`.
    fn run_in(&self, cx: &Cx, st: &Reader<'_, '_>) -> Run {
        Run {
            copy: self.amb.in_the_copy,
            branch: cx.k.theory().digest(st),
            depth: cx.lvl().0,
        }
    }

    /// [`SHOWN_STEPS`] scaled from a message's cap to this hover's. (The hover's cap is one byte under the bound that it was made from.)
    fn hover_steps(&self) -> u64 {
        let a_byte = SHOWN_STEPS / crate::report::SHOWN_CAP as u64;
        a_byte.saturating_mul(self.hover_cap().0 as u64 + 1)
    }

    /// The note of a type for which [`Self::read_back_for_a_hover`] gave `None`. The row holds words and no type, whole, as [`Self::note_words`] leaves them.
    fn note_a_type_not_shown(&mut self, at: At, kind: InfoKind, run: Run) {
        if !self.recording() {
            return;
        }
        let At { span, about } = at;
        self.info.push(Info {
            span,
            about,
            kind,
            ty: TYPE_NOT_SHOWN.to_string(),
            names: Vec::new(),
            cut: None,
            run: Some(run),
        });
    }

    /// [`Self::note_the_arrows`] at a type that has been read back: `t`, which stands in `cx`, from `pieces`, when the live names are those of `cx`.
    fn note_node_at(
        &mut self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        at: At,
        (t, pieces): (TmId, &[Val]),
        kind: InfoKind,
        below: u32,
    ) {
        let At { span, about } = at;
        let (shown, names, cut) = {
            let t = self.metas.zonk_to_show(self.terms(), st, t);
            let (depth, place) = (cx.k.lvl().0, cx.place_in_a_leaf());
            let names = (self.live_names.as_ref()).expect("the caller has moved them here");
            let at = (place.as_ref(), &names.0.scope);
            let t = self.as_a_hover_writes(st, at, (depth, t));
            // (taken only now: a tactic may catch the end of its steps and go on)
            let (mut live, lets) = (self.live_names.take()).expect("as above");
            let cap = self.hover_cap().0;
            let at_sight = types_at_sight(&cx.k, st, &[t], depth);
            let ((s, noted, open), cut, shared) =
                self.hover_text(live.scope(), (depth, t), (&at_sight, None));
            self.hover_printed(s.len());
            let reach = cx.reach();
            let names = names_in(noted, &reach);
            let to_read = open || cut.is_none() && self.is_read_back(&s);
            let to_read = to_read.then(|| self.at_a_hover(cx));
            let again = open || to_read.is_some();
            if again || (cfg!(debug_assertions) && self.info.len().is_multiple_of(7)) {
                live.printed(self.printed_early.len());
                if again {
                    let n = self.printed_early.len() as u32;
                    cx.postponed.hovers.borrow_mut().insert(n, cx.k.clone());
                }
                self.printed_early.push(PrintedEarly {
                    info: self.info.len(),
                    span,
                    ty: t,
                    from: if open { pieces.to_vec() } else { Vec::new() },
                    depth,
                    open,
                    reach,
                    lets: (below, lets.moves()),
                    at_sight,
                    place: place.filter(|_| open),
                    to_read,
                    opened: self.amb.opened_in_a_guest.clone(),
                });
            }
            // (every node is checked to depth 300, and every 997th beyond it, because a fresh
            // replay costs the whole context. A text the cap cut is not compared: the replay reads
            // the whole term for the hidden binders it mentions, the cut print only what it shows,
            // so the two may name a hidden binder differently. The replay prints at the hover's own place, so that only the names can differ: a
            // message's print also depends on which bodies the task has read, [`Self::hover_place`].)
            debug_assert!(
                cut.is_some()
                    || shared
                    || !(depth <= 300 || self.info.len().is_multiple_of(997))
                    || s == cx.show_term_as_a_hover(st, self, t, cap),
                "the live display names drifted from a fresh replay: live {s:?}, fresh {:?}",
                cx.show_term_as_a_hover(st, self, t, cap)
            );
            self.live_names = Some((live, lets));
            (s, names, cut)
        };
        self.info.push(Info {
            span,
            about,
            kind,
            ty: shown,
            names,
            cut,
            run: Some(self.run_in(cx, st)),
        });
    }

    /// `t`, a hover's type over the `depth` variables of `names`, with what the text at `place` writes put for what it cannot name ([`WrittenHere`]).
    fn as_a_hover_writes(
        &self,
        st: &mut Reader<'_, '_>,
        (place, names): (Option<&WrittenAt>, &crate::live_scope::LiveScope<'_>),
        (depth, t): (u32, TmId),
    ) -> TmId {
        let (place, mut asks) = (place.filter(|it| !it.written.tells_nothing()), false);
        if place.is_some() {
            derived::free_levels(self.terms(), t, depth, &mut |l| {
                asks |= !names.writable(l as usize)
            });
        }
        let put = place.filter(|_| asks).and_then(|place| {
            let (of, in_hand) = (
                (self.seen, &self.metas),
                self.functions_in_hand_now_or_before(),
            );
            self.asking_for_hovers(st, (&place.written, place.env?), |st, asked| {
                place.asking(of, st, in_hand.iter(), |at, st| asked.put(at, st, depth, t))
            })
        });
        put.map_or(t, |it| it.0)
    }

    /// What `ask` gives, and what it has worked out of `written`, as for a goal with the environment `env`. `None` once the task's hovers have spent a sixteenth of the step limit on it.
    fn asking_for_hovers<R>(
        &self,
        st: &mut Reader<'_, '_>,
        (written, env): (&WrittenAtALeaf, Env),
        ask: impl FnOnce(&mut Reader<'_, '_>, &WrittenHere) -> R,
    ) -> Option<(R, WrittenNow)> {
        let left = (self.seen.max_steps() / 16).checked_sub(self.hovers_asked_for.get())?;
        let (began, asked) = (st.steps(), WrittenHere::of_a_goal(env));
        let answer = st.broken_off_at(began + left, |st| ask(st, &asked));
        let list = asked.so_far();
        // (going through the list and its pairs counts no step)
        let looked_at = written.calls.borrow().len().min(MOST_PAIRS_LOOKED_AT);
        let nodes: usize = list.pairs.iter().map(|pair| pair.size).sum();
        let cost = st.steps() - began + (looked_at + nodes) as u64;
        self.hovers_asked_for.update(|spent| spent + cost);
        Some((answer?, list))
    }

    /// A value printed in `cx`, level parameters by name, the index unifier's toolkit computed
    /// away where that leaves a smaller term ([`tidy::tidy`]).
    pub fn show_val(&self, cx: &Cx, st: &mut Reader<'_, '_>, v: &Val) -> Part {
        self.shown(cx, st, v, false).0
    }

    /// [`Elab::show_val`] for a tactic, with the variables that the print shows and the source cannot name, and, if `kept`, with the term that is shown.
    pub(crate) fn shown_val(
        &self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        v: &Val,
        kept: bool,
    ) -> (Part, Few<NotInScope>, Option<Printed>) {
        let (shown, metas, term) = self.shown_with_its_term(cx, st, v, false);
        let print = (term.filter(|_| kept).zip(metas.names)).map(|(term, by)| Printed {
            quoted: shown.print().into_text(),
            term,
            names: (*by).clone(),
            told_computed: false,
            a_part: None,
        });
        (shown, metas.not_in_scope, print)
    }

    /// The formula `f` read back in `cx`, where its face is not assumed, for [`Self::show_formula_read_back`]: its term, or the words that stand for one that is not written out.
    /// To read it back counts steps, and to print it counts none: so a refusal that prints its face twice reads it back once.
    pub(crate) fn read_back_a_formula(
        &self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        f: Val,
    ) -> Result<TmId, Part> {
        match self.ready_to_show(cx, st, None, &f, false, &Default::default()) {
            Ok((t, _)) => Ok(t),
            Err((words, _)) => Err(words),
        }
    }

    /// Prints a formula that [`Self::read_back_a_formula`] has read back in `cx`, and also returns the variables that the formula shows and that the source
    /// cannot name: `λ _. t` at a path binds a dimension that the face of a refusal speaks of, `x = 0`. `shown_in`: the context in which the refusal
    /// shows its terms, which is `cx`, on a face or not, or `cx` under further binders. The formula's variables are named as `shown_in` names them: in `λ _ x. suc x` the
    /// dimension gives way to the text's `x`.
    pub(crate) fn show_formula_read_back(
        &self,
        cx: &Cx,
        shown_in: &Cx,
        st: &mut Reader<'_, '_>,
        read: &Result<TmId, Part>,
    ) -> (String, Part, Few<NotInScope>) {
        let (part, unnamed) = match read {
            Ok(t) => {
                let further = shown_in.k.lvl().0 - cx.k.lvl().0;
                let t = crate::elab::termmap::shifted(self.terms(), *t, 0, further);
                let (mut texts, names) = shown_in.show_terms_naming(st, self, &[t], &[], false);
                let (text, _) = texts.pop().expect("a text for the term");
                let unnamed = names.not_in_scope_in(&text, &|l| shown_in.made_for(self, l), &|l| {
                    shown_in.blank_that_binds(self.terms(), l)
                });
                (text, unnamed)
            }
            Err(words) => (words.clone(), Few::default()),
        };
        let part = part.plain();
        (part.print().into_text(), part, unnamed)
    }

    /// [`Self::level_place`] as a datum of a message, and the same place.
    fn level_shown(
        &self,
        lines: &crate::span::LineMap,
        p: antt_terms::level::LevelParam,
    ) -> (crate::matter::reason::LevelShown, error::Related) {
        let legend = self.level_legend(p);
        let solved_to = self.metas.level_solution(p).map(|_| {
            let names = self.metas.level_names(&self.level_names);
            self.metas
                .zonk_level(&antt_terms::level::Level::param(p, 0))
                .show_with(&|q| match names.get(q.0 as usize) {
                    Some(n) => n.to_string(),
                    None => format!("?ℓ{}", q.0),
                })
        });
        let solved = (solved_to.as_ref())
            .map(|now| format!(" (since solved to `{now}`)"))
            .unwrap_or_default();
        let place = error::Related::Introduced {
            name: legend.name.clone(),
            describe: format!("{}{solved}", legend.whose),
            at: legend.site,
        };
        let shown = crate::matter::reason::LevelShown {
            shown_as: crate::matter::MetaName::shown_as(legend.name),
            solved_to: solved_to.map(crate::matter::ShownLevel::as_printed),
            stands_for: crate::matter::NotYet::of(
                crate::matter::Outstanding::WhatAMetavariableStandsFor,
                legend.whose.into(),
            ),
            at: self.place_of_text(lines, legend.site),
        };
        (shown, place)
    }

    /// What the level metavariable `p` stands for, as a message says it ("`?ℓ0` is the level
    /// argument {ℓ} of `f` (introduced at 3:9)"; of one solved to a compound level, "`?ℓ1` (since
    /// solved to `?ℓ0 + 1`) is …"), and the same as one of the error's places.
    fn level_place(
        &self,
        lines: &crate::span::LineMap,
        p: antt_terms::level::LevelParam,
    ) -> (Parts, error::Related) {
        let legend = self.level_legend(p);
        let at = self.place_of_text(lines, legend.site);
        // (only [`ShownMetas::note_as_recorded`] lists a solved level metavariable, one solved to
        // a compound level: a text printed as recorded still writes it; say what it was solved to)
        let solved = self.metas.level_solution(p).map(|_| {
            let names = self.metas.level_names(&self.level_names);
            let now = self
                .metas
                .zonk_level(&antt_terms::level::Level::param(p, 0))
                .show_with(&|q| match names.get(q.0 as usize) {
                    Some(n) => n.to_string(),
                    None => format!("?ℓ{}", q.0),
                });
            format!(" (since solved to `{now}`)")
        });
        let solved = solved.unwrap_or_default();
        let said = crate::m![
            format!(
                "`{}`{solved} is {} (introduced at ",
                legend.name, legend.whose
            ),
            at,
            ")"
        ];
        let place = error::Related::Introduced {
            name: legend.name,
            describe: format!("{}{solved}", legend.whose),
            at: legend.site,
        };
        (said, place)
    }

    /// The clause a refusal quotes about `shown`, empty if it lists nothing: " — here `?0` is the
    /// implicit argument {A} of `f` (introduced at 3:9), `?ℓ0` is …" (metavariables, then level
    /// ones: the first four, then how many more), then "the `_` at 19:20 was given its value when
    /// the text at 19:32–19:35 was checked" for the first three of [`ShownMetas::decided`], etc. Last, the variables that it shows and the text
    /// does not name ([`Self::not_in_scope`]).
    pub fn whose(&self, shown: &ShownMetas) -> error::Legend {
        let form = (shown.form.as_deref().cloned())
            .map_or_else(Default::default, |said| error::Legend::of(said, Vec::new()));
        (self.whose_blanks(shown).then(self.not_in_scope(shown))).then(form)
    }

    /// Adds [`Self::not_in_scope`] to a refusal whose terms were shown one by one in `cx`, after what was found. `unnamed`: the variables that those prints have shown and the text cannot
    /// name. It is said of those that the refusal shows, by name, and does not tell of yet.
    #[cold]
    #[inline(never)]
    pub(crate) fn say_what_the_text_cannot_name(
        &self,
        cx: &Cx,
        unnamed: &[NotInScope],
        refusal: &mut ElabError,
    ) {
        let message = &refusal.message;
        let parts = (message.found().iter()).chain(message.advice().unwrap_or_default());
        let names: Vec<String> = parts
            .flat_map(|part| match part {
                Part::Term(term) | Part::Clipped(term, _) => {
                    let (syntax, text) = (antt_text::show::Syntax::Surface, part.print());
                    let mut names = antt_text::show::variables_shown(syntax, term);
                    // (a clipped text may end before the name)
                    names.retain(|name| text.contains(&**name));
                    names
                }
                _ => Vec::new(),
            })
            .collect();
        let (reach, mut shown) = (cx.reach(), ShownMetas::default());
        for one in unnamed.iter().filter(|one| names.contains(&one.name)) {
            let name = crate::names::shown(&one.name).into_owned();
            // (of a hypothesis that no pattern names only whose it is can be said, as of the kernel's words)
            if !(refusal.related).contains(&error::Related::NotInScope { name })
                && (matches!(one.made_for, Some(MadeFor::AHypothesis(..)))
                    || !reach.is_an_unnamed_hypothesis(Lvl(one.level)))
            {
                shown.and_not_in_scope(std::slice::from_ref(one));
            }
        }
        if !shown.not_in_scope.is_empty() {
            let (said, related) = self.not_in_scope(&shown).into_reason();
            let added = crate::matter::Added::WhatTheTextCannotName { said };
            (refusal.message).adding(|| Some(added.clone()), |message| added.apply(message));
            refusal.related.extend(related);
        }
    }

    /// " — `A` is not in scope here, …": the variables that the printed terms show and that the source cannot name where the refusal stands
    /// ([`ShownMetas::not_in_scope`]), each by the name that it is shown by. A goal's context flags such a variable, and a refusal shows no context.
    /// Empty if there is none.
    fn not_in_scope(&self, shown: &ShownMetas) -> error::Legend {
        use crate::matter::reason::Unnamed;
        // (of an induction hypothesis that no pattern has named, only whose it is, where that is known: the advice to name it on the left does not fit)
        let all: Vec<&NotInScope> = (shown.not_in_scope.iter())
            .filter(|one| {
                matches!(one.made_for, Some(MadeFor::AHypothesis(..)))
                    || !shown.unnamed_hyps.contains(&one.name)
            })
            .collect();
        if all.is_empty() {
            return error::Legend::default();
        }
        let related = (all.iter())
            .map(|shown_as| error::Related::NotInScope {
                name: crate::names::shown(&shown_as.name).into_owned(),
            })
            .collect();
        let lines = self.toks.lines(self.src);
        let mut variables = Vec::new();
        for one in &all {
            let shown_as = || self.named_as_shown(&crate::names::shown(&one.name));
            // (what a nested action of a `do` statement gave)
            if let Some(MadeFor::AnAction(action)) = &one.made_for {
                variables.push(Unnamed::GivenByAnAction {
                    shown_as: shown_as(),
                    action: self.quoted_as_kept(action),
                    to_name_it: crate::matter::NotYet::of(
                        crate::matter::Outstanding::HowToNameWhatAnActionGave,
                        crate::scope::how_to_name_what_it_gave(&one.name, action).into(),
                    ),
                });
            }
            // (A function whose clauses are being read, and which stands as a variable meanwhile ([`AmbientShared::opaque_fns`]): the text writes it by its own name, so only a nearer binder of that spelling
            // takes it out of scope.)
            let function = match one.made_for {
                Some(MadeFor::AFunction(name)) => Some(name),
                _ => (self.amb.opaque_fns.iter())
                    .find(|f| f.1.0 == one.level)
                    .map(|f| self.name(f.0)),
            };
            if let Some(name) = function {
                variables.push(Unnamed::HiddenFunction {
                    shown_as: shown_as(),
                    function: self.named_bare(&self.terms().name_str(name), None),
                });
            }
            if let Some(MadeFor::AHypothesis(field, can_be_named)) = one.made_for {
                variables.push(Unnamed::InductionHypothesis {
                    shown_as: shown_as(),
                    field: field.map(|field| self.named_bare(&self.terms().name_str(field), None)),
                    can_be_named,
                });
            }
            // (the text has no place to name it: the advice for a variable that a clause passes over does not fit)
            if one.made_for == Some(MadeFor::ASection) {
                variables.push(Unnamed::PlaceOfASection {
                    shown_as: shown_as(),
                });
            }
            if one.made_for == Some(MadeFor::AHostsOwn) {
                variables.push(Unnamed::NotLent {
                    shown_as: shown_as(),
                });
            }
            if let Some(MadeFor::AMatchedArgument(argument)) = one.made_for {
                variables.push(Unnamed::MatchedByTheClauses {
                    shown_as: shown_as(),
                    argument,
                });
            }
            if one.made_for.is_none() && function.is_none() {
                variables.push(match (one.blank, one.written_as.as_deref()) {
                    (Some(at), _)
                        if crate::elab::shows::matches_sem::a_records_pattern_is_at(self, at) =>
                    {
                        Unnamed::LeftToARest {
                            shown_as: shown_as(),
                            at: self.place_of_text(&lines, at),
                        }
                    }
                    (Some(at), _) => Unnamed::BoundAsABlank {
                        shown_as: shown_as(),
                        at: self.place_of_text(&lines, at),
                    },
                    // (no pattern passes it over: "name it on the left" would be false advice)
                    (None, Some((written, hidden_by_a_nearer))) => Unnamed::WrittenElsewhere {
                        shown_as: shown_as(),
                        written: self.named_as_shown(&crate::names::shown(written)),
                        hidden_by_a_nearer: *hidden_by_a_nearer,
                    },
                    (None, None) if one.dimension => Unnamed::Dimension {
                        shown_as: shown_as(),
                    },
                    (None, None) => Unnamed::Variable {
                        shown_as: shown_as().of_an_instance(one.instance),
                    },
                });
            }
        }
        error::Legend::of(
            crate::matter::reason::Clause::NotInScope { variables },
            related,
        )
    }

    /// [`Self::whose`] without the clause about variables.
    fn whose_blanks(&self, shown: &ShownMetas) -> error::Legend {
        use crate::matter::MetaName;
        use crate::matter::reason::{Clause, Decided, Shown};
        if shown.is_empty() {
            return error::Legend::default();
        }
        let lines = self.toks.lines(self.src);
        // (the places named, as data: ALL of them, where the text stops at four and at three)
        let mut related: Vec<error::Related> = Vec::new();
        let (mut all, mut met): (Vec<Shown>, Set<_>) = Default::default();
        for m in shown
            .terms
            .iter()
            .filter(|m| met.insert(shown.name_of(&self.metas.numbers(), **m)))
        {
            let o = &self.metas.entry(*m).origin;
            related.push(error::Related::Introduced {
                name: shown.name_of(&self.metas.numbers(), *m),
                describe: self.described(*m),
                at: o.site(),
            });
            let (shown_as, at) = (
                MetaName::shown_as(shown.name_of(&self.metas.numbers(), *m)),
                self.place_of_text(&lines, o.site()),
            );
            // (a written `_` and a hole are said to be that, where they are written; what the elaborator inferred is described and said to be introduced there)
            all.push(match o {
                meta::Origin::Placeholder { .. } => Shown::Blank { shown_as, at },
                meta::Origin::Hole { .. } => Shown::Hole { shown_as, at },
                _ => Shown::Introduced {
                    shown_as,
                    stands_for: self.described_as_data(*m),
                    at,
                },
            });
        }
        for p in shown.levels.iter() {
            let (level, place) = self.level_shown(&lines, *p);
            related.push(place);
            all.push(Shown::Level { level });
        }
        // (a value the reader did not write: which `_` it is and where it got the value)
        let mut decided: Vec<Decided> = Vec::new();
        for m in shown.decided.iter() {
            let e = self.metas.entry(*m);
            if let Some(by) = e.solved_at {
                related.push(error::Related::Decided {
                    placeholder: e.origin.site(),
                    by,
                });
            }
            decided.push(Decided {
                blank: self.place_of_text(&lines, e.origin.site()),
                when: (e.solved_at).map(|at| self.stretch_of_text(&lines, at)),
            });
        }
        let said = Clause::WhatIsShown {
            shown: all,
            decided,
        };
        error::Legend::of(said, related)
    }

    /// The place of the token that begins at `at`, in a text that antt's lexer has read. It is cheap enough for a refusal that may be caught.
    fn place_of_the_token(&self, at: Span) -> Option<crate::message::Place> {
        let toks = (!self.toks.minted).then_some(&self.toks.toks)?;
        let from = toks.partition_point(|tok| tok.span.start < at.start);
        let mut there = (toks[from..].iter()).take_while(|tok| tok.span.start == at.start);
        (there.find(|tok| !tok.kind.is_virtual())).map(crate::message::Place::of)
    }

    /// The place `at` of this text, to be a part of a message. A reader of antt's own words sees the line and the column where it
    /// begins, `3:9`; another front end can write a place of its user's file.
    pub(crate) fn place_of_text(
        &self,
        lines: &crate::span::LineMap,
        at: Span,
    ) -> crate::message::Place {
        crate::message::Place::new(self.src, lines, at)
    }

    /// [`crate::message::Place::range`] of this text, as a datum of a message.
    fn stretch_of_text(
        &self,
        lines: &crate::span::LineMap,
        at: Span,
    ) -> crate::matter::reason::Stretch {
        let end = match at.placed() {
            crate::span::Placed::Ticket(_) => None,
            _ => Some(Span {
                start: at.end,
                end: at.end,
            }),
        };
        crate::matter::reason::Stretch {
            whole: self.place_of_text(lines, at),
            end: end.map(|end| self.place_of_text(lines, end)),
        }
    }

    /// The solver's reason ([`Elab::because`]), then what each of `metas` stands for
    /// ([`Elab::whose`]) — all of them when the solver has no reason, else those the reason has
    /// not named: the reason explains the metavariable it is about, and the two sides a message
    /// prints can show others.
    pub fn because_and_whose(&self, e: &unify::UnifyError, metas: &ShownMetas) -> error::Why {
        self.then_whose(self.the_solvers_reason(e), metas).into()
    }

    /// `why`, then what each of `metas` that `why` has not named stands for.
    pub fn then_whose(&self, why: error::Legend, metas: &ShownMetas) -> error::Legend {
        if why.is_empty() {
            return self.whose(metas);
        }
        let rest = {
            let named: Vec<&str> = why.names().collect();
            self.not_named(&named, metas)
        };
        let more = self.whose(&rest);
        why.then(more)
    }

    /// [`Self::then_whose`] for an [`error::Why`]; the result is a `Why` too.
    pub fn and_whose(&self, why: error::Why, metas: &ShownMetas) -> error::Why {
        self.then_whose(why.clause(), metas).into()
    }

    /// `metas` without the metavariables and level metavariables printed as one of `named`
    /// ("?0", "?ℓ1"): what a reason that names those leaves for a closing clause to explain.
    fn not_named(&self, named: &[&str], metas: &ShownMetas) -> ShownMetas {
        ShownMetas {
            terms: (metas.terms.iter().copied())
                .filter(|m| !named.contains(&metas.name_of(&self.metas.numbers(), *m).as_str()))
                .collect(),
            levels: (metas.levels.iter().copied())
                .filter(|p| !named.contains(&self.metas.level_meta_legend(*p).name.as_str()))
                .collect(),
            decided: metas.decided.clone(),
            shown_as: metas.shown_as.clone(),
            unnamed_hyps: metas.unnamed_hyps.clone(),
            printed: Few::default(),
            not_in_scope: metas.not_in_scope.clone(),
            names: metas.names.clone(),
            form: metas.form.clone(),
        }
    }

    /// [`Elab::show_val`], with the unsolved metavariables and level metavariables of the term read
    /// back and tidied for it (before [`Elab::show_tm`]'s rewrites, in the term's child order; then
    /// any that only the term as printed shows, such as an earlier case's hole read back) and the
    /// decided `_` whose values it shows. Finding those costs a second counted read-back, made
    /// only once a comparison has solved a written `_` in the declaration.
    pub fn show_val_metas(&self, cx: &Cx, st: &mut Reader<'_, '_>, v: &Val) -> (Part, ShownMetas) {
        self.shown(cx, st, v, true)
    }

    /// [`Elab::show_val_metas`] for two such values.
    pub fn show_two_vals_metas(
        &self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        first: &Val,
        second: &Val,
    ) -> [(Part, ShownMetas); 2] {
        self.shown_together(cx, st, None, [first, second], true, false)
    }

    /// [`Elab::show_two_vals_metas`] for values of any size (a compiled case, in a boundary refusal), each printed no further than a
    /// message quotes ([`crate::report::PRINT_CAP`]). [`Elab::two_types`] does the same for a mismatch's types. `ty`: the type of the two, if the caller has it
    /// ([`read_back_to_show_at`]).
    pub fn show_two_vals_metas_capped(
        &self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        ty: Option<Val>,
        first: &Val,
        second: &Val,
    ) -> [(Part, ShownMetas); 2] {
        self.shown_together(cx, st, ty, [first, second], true, true)
    }

    /// The two types of a `TypeMismatch` at `at`, each made ready to print as [`Elab::shown`] does (`decided` as there), to the goal
    /// records' cap, with what they show. While it runs the failure is noted ([`FailedTypes`]), so that a limit met here leaves the
    /// refusal its kind and place.
    pub(crate) fn two_types(
        &self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        expected: &Val,
        actual: &Val,
        at: Span,
        decided: bool,
    ) -> (Part, Part, ShownMetas) {
        let _printing = self.deciding(|| FailedTypes {
            at,
            steps: st.steps(),
        });
        let settled = self.seen.lines_settled();
        let mut both = self.shown_together(cx, st, None, [expected, actual], decided, true);
        // (where the two have an item at different levels, both levels are to stand in the sentence)
        if self.seen.unsettles_lines(settled) {
            both = self.shown_together(cx, st, None, [expected, actual], decided, true);
        }
        if both.iter().any(|it| it.0.print().contains('⦃')) {
            self.look_ups.reads_types_back.set(true);
            let read = self.shown_together(cx, st, None, [expected, actual], decided, true);
            self.look_ups.reads_types_back.set(false);
            // (both or none, since the two texts are compared)
            if self.look_ups.all_were_read.take() {
                both = read;
            }
        }
        let [(expected, mut metas), (actual, more)] = both;
        metas.extend(more);
        (expected, actual, metas)
    }

    /// The two types that [`Self::two_types`] gave as `sides`, with `shown`, printed once more and further, if the message's cap cut either, or they read alike and hold a fold: for the question where the two
    /// part, and for nothing else ([`crate::report::where_they_differ_further_on`]). Printing counts no step.
    pub(crate) fn two_types_further_on(
        &self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        sides: [&str; 2],
        shown: &ShownMetas,
    ) -> Option<[Part; 2]> {
        let [(one, _), (other, _)] = &shown.printed[..] else {
            return None;
        };
        let alike_by_a_fold = sides[0] == sides[1] && crate::report::marks_in(sides[0]).folded;
        if !(sides.iter()).any(|text| text.ends_with(antt_text::print::CUT_MARKER))
            && !alike_by_a_fold
        {
            return None;
        }
        let hyps: Vec<Lvl> = (cx.unnamed_hyp_levels().into_iter()).collect();
        let cap = Some(crate::report::MATCHED_PRINT_CAP);
        let (texts, _) = cx.show_terms_naming_as_far_as(st, self, &[*one, *other], &hyps, cap);
        let mut texts = texts.into_iter().map(|(text, _)| text);
        let [mut one, mut other] = [texts.next()?, texts.next()?];
        // (in full if either is cut here too, as in [`Self::shown_together_naming`])
        let cut = |text: &Part| text.print().ends_with(antt_text::print::CUT_MARKER);
        if cut(&one) || cut(&other) {
            [one, other] = [one, other].map(Part::with_every_implicit_written);
        }
        Part::tell_apart(&mut one, &mut other, |x, y| x.print() == y.print());
        Some([one, other])
    }

    /// Records jobs that, after the task, put what the two sides of the refusal at `at` compute to
    /// before its own sentence ([`NfSide`]). `sides`: each side's label and quoted text. `printed`: the
    /// two terms behind them. It evaluates nothing but the two values' heads (below).
    /// A side that has a hole or `?N`, which no later task can evaluate, is not normalized: its term is kept as it is, for `session/words/asked.rs` to
    /// walk, with its context ([`NfSide::over`]). The other side is computed all the same if the two have different heads: `T (leb 3 2)` against `Unit {?ℓ}` is told as `Empty`.
    /// Records nothing if `printed` is not two terms,
    /// or if one of them names a `let`, as a side that was too large to write out does.
    /// `values`: the two sides as values. They are forced to head form ([`Self::stuck_on`]; of a stuck call of a native operation at the
    /// head, the arguments that the kernel has forced are gone through again). A head that the failed comparison has forced already is
    /// kept and costs next to nothing again. Any other forcing counts steps, and can meet a limit, as the printing of the two sides
    /// just before this call can.
    pub(crate) fn compute_sides_later(
        &mut self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        at: Span,
        what: &str,
        sides: [(&str, &str); 2],
        printed: &[(TmId, ContextNames)],
        values: [Val; 2],
    ) {
        self.compute_sides_later_over(cx, None, st, at, what, sides, printed, values);
    }

    /// Records a job for the refusal at `at`, which says that a search of the type `v` has found nothing and quotes `v` as `quoted`. `t`: `v`
    /// read back in `cx`. It is an [`NfSide`] that stands alone: after the task the session looks for the abstract definitions that parts
    /// of `v` are stuck on (`session/words/asked.rs`, `stuck_in`), and shows `v` computed, if that is much shorter than a long quote. Nothing is evaluated here but
    /// what [`Self::stuck_on`] forces. That counts steps: a few, where a search has been through `v`.
    pub(crate) fn look_later_for_what_it_is_stuck_on(
        &mut self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        at: Span,
        quoted: &str,
        (v, t): (Val, TmId),
    ) {
        let names_a_let = !(cx.written_lets_named_by(self.terms(), t, cx.lvl().0, &[])).is_empty();
        let read = names_a_let.then(|| read_back_to_show_in(&cx.k, st, None, v, &[]));
        let t = self.written_out_if_small(read.flatten().unwrap_or(t));
        // (too long to show, and not by what it repeats)
        let mut nodes = 0;
        self.terms().for_each_reachable(&[t], |_, _| nodes += 1);
        if nodes > SHOWN_STEPS / 4
            && termmap::size_at_most(self.terms(), t, SHOWN_STEPS as usize).is_none()
        {
            return;
        }
        let (texts, names) = cx.show_terms_naming(st, self, &[t], &[], false);
        let (sides, printed) = ([("searched", quoted)], [(t, names)]);
        self.compute_sides_later_over(cx, None, st, at, "type", sides, &printed, [v]);
        // (a later task knows no metavariable, and would print a solved one, such as a `where` function, by its number)
        let holds_a_metavariable = meta::a_metavariable_in(self.terms(), t).is_some();
        for job in &mut self.side_jobs {
            if holds_a_metavariable {
                job.spec = Err(String::new());
            }
            (job.side.iter_mut()).for_each(|side| side.whole = *texts[0].0.print() == *quoted);
        }
    }

    /// `t` with its solved metavariables written out, unless that may be a tree of more than [`SHOWN_STEPS`] nodes. No step is counted.
    fn written_out_if_small(&self, t: TmId) -> TmId {
        let (ts, most) = (self.terms(), SHOWN_STEPS as usize);
        let size = || (self.metas).zonked_size_within(ts, &mut Map::new(), t, most);
        match meta::a_metavariable_in(ts, t).and_then(|_| size()) {
            Some(size) if size <= SHOWN_STEPS => {
                self.metas.zonk_to_show_what_the_kernel_shows(ts, t)
            }
            _ => t,
        }
    }

    /// If one of `printed`, terms of `cx` or of a context that extends it, is longer than a line, records a job for each of the first few that `refusal` quotes, the long ones first and then, if one of those has a job, the short ones, so that all read alike: after the task the session shows them computed, if that is much shorter.
    /// If none is long, each term that asks for it ([`Printed::told_computed`]) stays, and what it computes to is told beside it.
    /// (None for a variable or a literal, which computes to itself.)
    /// No step is counted: the refusal may be caught, and the text admitted.
    #[cold]
    #[inline(never)]
    fn compute_long_terms_later(
        &mut self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        printed: &[Printed],
        refusal: &ElabError,
    ) {
        const MOST: usize = 24;
        let (long, short): (Vec<_>, Vec<_>) = (printed.iter())
            .filter(|it| it.a_part.is_none())
            .filter(|it| !matches!(self.terms().get(it.term), Tm::Var(_) | Tm::Lit(_)))
            .partition(|it| it.quoted.len() > crate::report::BY_SHAPE.width);
        let asks = || short.iter().filter(|it| it.told_computed).take(MOST);
        if long.is_empty() && asks().next().is_none() {
            return;
        }
        let own =
            |job: &NfJob| (job.side.as_ref()).is_some_and(|it| it.of_a_later_refusal.is_none());
        self.side_jobs.retain(own);
        if !NfSide::all_of(&self.side_jobs, refusal) {
            self.side_jobs.clear();
        }
        if long.is_empty() {
            for one in asks() {
                if let Some(mut job) = self.to_show_computed(cx, st, refusal.span, one) {
                    job.side.iter_mut().for_each(|side| side.told_beside = true);
                    self.side_jobs.push(job);
                }
            }
            return;
        }
        let before = self.side_jobs.len();
        let said = what_it_quotes(refusal);
        let longs = long.len();
        for (k, one) in long.into_iter().chain(short).enumerate() {
            // (a searched type of which a part is quoted does not compute that part)
            let is_it = |it: &NfSide| it.quoted == one.quoted && (it.whole || it.is != "searched");
            let asked = |job: &NfJob| job.side.as_ref().is_some_and(is_it);
            let is_long = |it: &NfSide| it.quoted.len() > crate::report::BY_SHAPE.width;
            if k == longs
                && !(self.side_jobs.iter()).any(|job| job.side.as_ref().is_some_and(is_long))
            {
                return;
            }
            // (a text that is cut does not tell which of two terms that begin alike it is)
            let alike = |it: &&Printed| it.a_part.is_none() && it.quoted == one.quoted;
            if self.side_jobs.len() < before + MOST
                && !(one.quoted.ends_with(antt_text::print::CUT_MARKER)
                    && printed.iter().filter(alike).count() > 1)
                && said.contains(&format!("`{}`", one.quoted))
                && !self.side_jobs.iter().any(asked)
                && let Some(job) = self.to_show_computed(cx, st, refusal.span, one)
            {
                self.side_jobs.push(job);
            }
        }
    }

    /// Records a job for each of `printed` that is a part of the goal which the refusal at `at` leaves, or stands around one ([`Printed::a_part`]). No step is counted.
    fn compute_parts_later(
        &mut self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        printed: &[Printed],
        at: Span,
    ) {
        for one in printed {
            let Some((part, is_around)) = one.a_part.as_deref().cloned() else {
                continue;
            };
            let mut job = (self.to_show_computed(cx, st, at, one)).unwrap_or_else(|| NfJob {
                spec: Err(String::new()),
                ..self.job_to_show_computed(cx, st, at, one, false)
            });
            if let Some(side) = &mut job.side {
                side.part_of_the_goal = Some(Box::new(error::Related::PartLeft(Box::new(part))));
                side.is_around_the_part = is_around;
            }
            self.side_jobs.push(job);
        }
    }

    /// The job that shows `printed`, which the refusal at `at` quotes, computed. It is a term of `cx`, or beneath binders that a tactic has opened there. None for a term that holds something open,
    /// names a `let`, or was printed over fewer variables. No step is counted.
    fn to_show_computed(
        &self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        at: Span,
        printed: &Printed,
    ) -> Option<NfJob> {
        let (term, depth) = (printed.term, printed.names.names.len() as u32);
        if depth < cx.k.lvl().0
            || self.holds_something_open(term)
            || !(cx.written_lets_named_by(self.terms(), term, depth, &[])).is_empty()
        {
            return None;
        }
        Some(self.job_to_show_computed(cx, st, at, printed, false))
    }

    /// [`Self::to_show_computed`]'s job, of any term; with `always`, also of one in which nothing can compute.
    fn job_to_show_computed(
        &self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        at: Span,
        printed: &Printed,
        always: bool,
    ) -> NfJob {
        let term = printed.term;
        let side = NfSide {
            at,
            spent: st.steps(),
            what: String::new(),
            is: String::new(),
            quoted: printed.quoted.clone(),
            term,
            assumed: Vec::new(),
            stuck_on: None,
            names_a_held_form: false,
            in_a_signature: false,
            differ: false,
            open: false,
            whole: true,
            only_long: true,
            told_beside: false,
            of_a_later_refusal: None,
            over: None,
            as_data: None,
            part_of_the_goal: None,
            is_around_the_part: None,
            of_hovers: Vec::new(),
        };
        NfJob {
            goal: 0,
            spec: cx.job_with_no_types(st, self, term, printed.names.clone(), always, &[]),
            record: None,
            reprint: None,
            side: Some(side),
            fields: Vec::new(),
            lines: Vec::new(),
            paths: false,
            asked: None,
        }
    }

    /// Keeps `term`, of which `print` was made under `names`, if a host wants heads: it is unfolded after the task if the declaration's refusal holds that very print. No step is counted.
    fn keep_for_its_head(
        &self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        (print, term): (&Part, TmId),
        names: &ContextNames,
    ) {
        const KEPT: usize = 16;
        let (true, Part::Term(shown)) = (self.seen.heads_are_wanted(), print) else {
            return;
        };
        let printed = Printed {
            quoted: String::new(),
            term,
            names: names.clone(),
            told_computed: false,
            a_part: None,
        };
        let job = self.job_to_show_computed(cx, st, Span::default(), &printed, true);
        // (the blanks in a `let`'s value are not filled in for a later task)
        if !job.spec.as_ref().is_ok_and(|spec| spec.lets.is_empty()) {
            return;
        }
        let mut kept = self.prints_for_a_host.borrow_mut();
        if kept.len() == KEPT {
            // (those go first that no refusal holds any more; of the others the first and the last stay)
            let last = self.last_prints.borrow();
            let there = |print| (last.iter()).any(|it| std::sync::Arc::as_ptr(&it.0) == print);
            kept.retain(|(it, _)| it.strong_count() > usize::from(there(it.as_ptr())));
            if kept.len() == KEPT {
                kept.remove(KEPT / 2);
            }
        }
        kept.push((std::sync::Arc::downgrade(shown), job));
    }

    /// The item or constructor that heads `ty`, a type or a part of one, as it stands, and those of its arguments that the host wants, each with its place. Nothing is computed, and no read is noted: `ty`
    /// names the item.
    #[expect(
        clippy::disallowed_methods,
        reason = "the name of an item that the value holds, for data beside a refusal"
    )]
    fn parts_wanted(&self, st: &Reader<'_, '_>, ty: Val) -> Option<PartsWanted> {
        use crate::session::ArgumentPlace::{FromTheEnd, FromTheStart};
        let (items, id) = (st.g.items(), |it| st.m.outer_id(it).1);
        let (name, arguments) = match st.m.view(st.peek(ty)) {
            Form::Record(record, _, all) => (&items.record(RecordId(id(record.0)))?.name, all),
            Form::Data(d, sort, _, all) => {
                (&items.data(DataId(id(d.0)))?.sorts[sort as usize].name, all)
            }
            Form::Con(c, all) => (&items.data(st.con(c).data)?.con(st.con(c)).name, all),
            Form::Call(d, _, all) | Form::Rigid(d, _, all) => (&items.def(st.def(d))?.name, all),
            _ => return None,
        };
        let all = arguments.len();
        let wanted = |k: usize| {
            let places = [FromTheStart(k), FromTheEnd(all - 1 - k)];
            (self.seen.parts_of_the_goal().iter())
                .any(|row| *row.of == **name && places.contains(&row.place))
        };
        let these = (arguments.iter().enumerate()).filter(|(k, _)| wanted(*k));
        Some((name.clone(), these.collect::<Vec<_>>())).filter(|(_, these)| !these.is_empty())
    }

    /// The jobs that tell a refusal at `at` the wanted parts of the innermost of `goals` around it. A part with wanted parts of
    /// its own is replaced by them. It reads values back, so near the step limit there are none.
    fn jobs_for_the_goal_around(
        &self,
        goals: &GoalsNoted,
        st: &mut Reader<'_, '_>,
        at: Span,
    ) -> Vec<NfJob> {
        let around = (goals.iter())
            .filter(|((start, end), _)| *start <= at.start && at.end <= *end)
            .min_by_key(|((start, end), _)| end - start);
        let Some((&(start, end), (cx, ty))) = around else {
            return Vec::new();
        };
        let wanted = |st: &Reader<'_, '_>, of: Val| {
            let (name, parts) = self.parts_wanted(st, of)?;
            Some((parts.into_iter().rev()).map(move |(place, part)| (name.clone(), place, part)))
        };
        let mut todo: Vec<_> = wanted(st, *ty).into_iter().flatten().collect();
        let mut jobs = Vec::new();
        // (a host that wants every part of every part gets the first few)
        for _ in 0..64 {
            let Some((of, place, part)) = todo.pop() else {
                break;
            };
            if st.steps_left() <= 4 * SHOWN_STEPS {
                self.seen.limit_felt(error::Limit::Steps);
                break;
            }
            let head = st.through_solutions(part).v;
            if let Some(within) = wanted(st, head) {
                todo.extend(within);
                continue;
            }
            let whose = (of.to_string(), place as u32, Span { start, end });
            jobs.push(self.job_for_a_part(cx, st, (part, at), whose));
        }
        jobs
    }

    /// The job that computes `part`, a value in `cx`, for what stands at `at`. The last argument: [`error::PartOfTheGoal`]'s first three fields.
    fn job_for_a_part(
        &self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        (part, at): (Val, Span),
        (of, place, checked): (String, u32, Span),
    ) -> NfJob {
        let (stated, found, read) = self.shown_with_its_term(cx, st, &part, false);
        let printed = Printed {
            quoted: stated.print().into_text(),
            term: read.unwrap_or_else(|| self.terms().add(Tm::Prf)),
            names: found.names.as_deref().cloned().unwrap_or_default(),
            told_computed: false,
            a_part: None,
        };
        let mut job = self.job_to_show_computed(cx, st, at, &printed, false);
        // (one that was too large to write out whole is not computed)
        if read.is_none() || job.spec.as_ref().is_ok_and(|spec| !spec.lets.is_empty()) {
            job.spec = Err(String::new());
        }
        if let Some(side) = &mut job.side {
            let part = Box::new(error::PartOfTheGoal {
                of,
                place,
                at: checked,
                stated,
                computed: None,
            });
            side.part_of_the_goal = Some(Box::new(error::Related::PartOfTheGoal(part)));
        }
        job
    }

    /// Takes what is to be computed after the task for the words of `refusal`: [`Elab::side_jobs`] if they were made for it, and the jobs of those of [`Elab::last_prints`] that it holds. Beside
    /// two sides only the long prints count, and beside a tactic's own jobs none.
    fn jobs_for_the_words_of(&mut self, refusal: &ElabError) -> Vec<NfJob> {
        let mut jobs = std::mem::take(&mut self.side_jobs);
        if !NfSide::all_of(&jobs, refusal) {
            jobs.clear();
        }
        let own = || {
            (jobs.iter().filter_map(|job| job.side.as_ref()))
                .filter(|side| side.of_a_later_refusal.is_none())
        };
        let sides: Vec<String> = (own().filter(|side| !side.only_long))
            .map(|side| side.quoted.clone())
            .collect();
        if own().next().is_some() && sides.len() != 2 {
            return jobs;
        }
        let counts =
            |side: &NfSide| sides.is_empty() || !(side.told_beside || sides.contains(&side.quoted));
        let holds = |print: &std::sync::Arc<antt_text::show::Term>| {
            (refusal.message.found().iter())
                .any(|part| matches!(part, Part::Term(it) if std::sync::Arc::ptr_eq(it, print)))
        };
        for (print, mut job) in self.last_prints.take() {
            if let Some(side) = (job.side.as_mut()).filter(|side| holds(&print) && counts(side)) {
                side.at = refusal.span;
                jobs.push(job);
            }
        }
        jobs
    }

    /// Whether the terms `a` and `b` are calls of one definition, or one declared type at whatever arguments, or are both of one other kind of node.
    fn of_one_head(&self, a: TmId, b: TmId) -> bool {
        let ts = self.terms();
        let head = |mut t: TmId| {
            while let Tm::App(f, _) = ts.get(t) {
                t = f;
            }
            ts.get(t)
        };
        match (head(a), head(b)) {
            (Tm::Def(c, _), Tm::Def(d, _)) => c == d,
            (Tm::DataTy(s, _), Tm::DataTy(t, _)) => s == t,
            (Tm::RecordTy(r, _), Tm::RecordTy(s, _)) => r == s,
            (x, y) => std::mem::discriminant(&x) == std::mem::discriminant(&y),
        }
    }

    /// [`Self::compute_sides_later`] for two sides that stand over a context which extends `cx` by binders alone, with no face assumed
    /// since: `deeper` is what each level of that context binds. `None`: they stand over `cx` itself. (With one side:
    /// [`Self::look_later_for_what_it_is_stuck_on`].)
    fn compute_sides_later_over<const N: usize>(
        &mut self,
        cx: &Cx,
        deeper: Option<(Vec<LevelKind>, unfold::HeldByLets)>,
        st: &mut Reader<'_, '_>,
        at: Span,
        what: &str,
        sides: [(&str, &str); N],
        printed: &[(TmId, ContextNames)],
        values: [Val; N],
    ) {
        self.side_jobs.clear();
        let open =
            |(t, _): &(TmId, _)| self.metas.undetermined_in(self.terms(), *t, true).is_some();
        if printed.len() != N {
            return;
        }
        // (A side that was too large to write out names `let`s. It is not computed, as when it was not shown at all. Any side may name one that holds the constant of an `unfold … in`.)
        let (deeper, held) = deeper.unzip();
        let depth = deeper
            .as_ref()
            .map_or(cx.k.lvl().0, |kinds| kinds.len() as u32);
        let held = held.unwrap_or_else(|| unfold::HeldByLets::at(cx, self));
        let names_a_let = |(t, _): &(TmId, _)| {
            let (lets, mut one) = (
                cx.written_lets_named_by(self.terms(), *t, depth, &[]),
                false,
            );
            derived::free_levels(self.terms(), *t, depth, &mut |l| {
                one |= lets.iter().any(|it| it.1 == l) && (deeper.is_some() || !held.one_is_by(l));
            });
            one
        };
        if printed.iter().any(names_a_let) {
            return;
        }
        let mut open: Vec<bool> = printed.iter().map(open).collect();
        // (Beside a side that stays as it is quoted, the other's normal form tells something only if the two have different heads as quoted: `T (leb 3 2)`
        // against `Unit {?ℓ}`. Under one head, `a ≡ ?0` against `b ≡ c`, it would only unfold that head on one side.)
        if let ([(one, _), (other, _)], true) = (printed, open.contains(&true))
            && self.of_one_head(*one, *other)
        {
            open.fill(true);
        }
        // (read off the faces as the context keeps them: no definition is looked at)
        let (ts, mut assumed) = (self.terms(), Vec::new());
        let faces = cx.assumed.iter().rev();
        for face in faces.flat_map(|it| antt_text::copy::conjuncts(ts, it.0)) {
            if let Tm::CofSym(d) = ts.get(face) {
                assumed.push(d);
            }
        }
        for (goal, ((is, quoted), (t, names))) in sides.into_iter().zip(printed).enumerate() {
            // (an empty reason: not computed, and nothing to be said)
            let spec = match &deeper {
                None => cx.normal_form_job(st, self, *t, names.clone(), false, &[]),
                // (Its variables get no types: the sides stand over the comparison's own context, whose entries need not be `cx`'s, and a
                // wrong type is worse than none.)
                Some(kinds) => cx.job_over(self, kinds.clone(), *t, names.clone(), false, &[]),
            };
            let (spec, over) = match open[goal] {
                true => (Err(String::new()), spec.ok()),
                false => (spec, None),
            };
            let [what, is, quoted] = [what, is, quoted].map(str::to_string);
            let stuck_on = self.stuck_on(cx, st, values[goal]);
            self.side_jobs.push(NfJob {
                goal,
                spec,
                record: None,
                reprint: None,
                fields: Vec::new(),
                lines: Vec::new(),
                paths: false,
                asked: None,
                side: Some(NfSide {
                    at,
                    spent: st.steps(),
                    what,
                    is,
                    quoted,
                    term: *t,
                    assumed: assumed.clone(),
                    stuck_on,
                    names_a_held_form: held.one_named_in(self.terms(), (depth, *t)).is_some(),
                    in_a_signature: self.signature_state.is_none(),
                    differ: true,
                    open: open[goal],
                    whole: false,
                    only_long: false,
                    told_beside: false,
                    of_a_later_refusal: None,
                    over,
                    as_data: None,
                    part_of_the_goal: None,
                    is_around_the_part: None,
                    of_hovers: Vec::new(),
                }),
            });
        }
        self.tell_the_sides_their_variables(cx);
    }

    /// A refusal's side may compute to a call with an argument that nothing tells, `od _ xs` of `ev u (cons x xs)`. The printer fills that blank from [`ContextNames::variables`], which gets
    /// the variables of [`NfSpec::types`]: their types have been read back already, so no step is counted. Left out: one that the text cannot name, one that a match has taken apart, and one
    /// whose type holds a metavariable.
    fn tell_the_sides_their_variables(&mut self, cx: &Cx) {
        let (ts, n) = (self.terms(), cx.k.lvl().0);
        let specs = (self.side_jobs.iter())
            .filter_map(|job| job.spec.as_ref().ok().or(job.side.as_ref()?.over.as_ref()));
        let named: std::collections::BTreeMap<u32, TmId> = specs
            .flat_map(|spec| spec.types.iter().map(move |&(ty, l)| (spec, l, ty)))
            .filter(|(spec, l, ty)| {
                spec.names.unwritable.get(*l as usize) == Some(&false)
                    && !cx.display.matched.has(Lvl(*l))
                    && !self.metas.holds_any_metavariable(ts, *ty)
            })
            .map(|(_, l, ty)| (l, ty))
            .collect();
        let over_all = |(l, ty): (u32, TmId)| {
            let moved = ts.rebuild_free_vars(ty, &mut |ts, _, i, under| {
                Ok::<_, ()>(ts.add(Tm::Var(antt_terms::syntax::Ix(i + n - l + under))))
            });
            Some((l, moved.ok()?))
        };
        let variables: Vec<(u32, TmId)> = named.into_iter().filter_map(over_all).collect();
        for spec in (self.side_jobs.iter_mut()).filter_map(|job| job.spec.as_mut().ok()) {
            spec.names.variables = (n, variables.clone());
        }
    }

    /// Says of the two sides that [`Elab::compute_sides_later`] has just recorded what they are, as data ([`NfSide::as_data`]). That call must have been given `compared.words()` and
    /// each side's `words()`: nothing checks it.
    pub(crate) fn the_sides_are(
        &mut self,
        compared: crate::matter::Compared,
        are: [crate::matter::SideIs; 2],
    ) {
        let sides = (self.side_jobs.iter_mut()).filter_map(|job| job.side.as_mut());
        for (side, is) in sides.zip(are) {
            side.as_data = Some((compared.clone(), is));
        }
    }

    /// Cancels the computing of each side that `as_quoted` marks, which then stays as quoted. Call it right after [`Elab::compute_sides_later`], which records both sides or none.
    fn leave_as_quoted(&mut self, as_quoted: [bool; 2]) {
        for (job, _) in (self.side_jobs.iter_mut().zip(as_quoted)).filter(|(_, it)| *it) {
            job.spec = Err(String::new());
        }
    }

    /// Says of the two sides that [`Elab::compute_sides_later`] has just recorded that no comparison found them to differ
    /// ([`NfSide::differ`]).
    pub(crate) fn the_sides_were_not_found_to_differ(&mut self) {
        for side in (self.side_jobs.iter_mut()).filter_map(|job| job.side.as_mut()) {
            side.differ = false;
        }
    }

    /// [`Elab::show_val_metas`]; `decided`: as for [`Elab::ready_to_show`]. The refusal that holds the print may show it computed ([`Elab::last_prints`]).
    /// (Out of line: it is for a message, and if it were inlined, its locals would lie
    /// in the frames of the recursions that call it.)
    #[cold]
    #[inline(never)]
    pub(crate) fn shown(
        &self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        v: &Val,
        decided: bool,
    ) -> (Part, ShownMetas) {
        // (a refusal that quotes an older print shows it as stated)
        const KEPT: usize = 16;
        let (text, found, term) = self.shown_with_its_term(cx, st, v, decided);
        if let (Part::Term(print), Some(term), Some(by)) = (&text, term, &found.names)
            && kind_of(st, *v) == LevelKind::Term
        {
            let printed = Printed {
                quoted: text.print().into_text(),
                term,
                names: (**by).clone(),
                told_computed: false,
                a_part: None,
            };
            self.keep_for_its_head(cx, st, (&text, term), by);
            if let Some(mut job) = self.to_show_computed(cx, st, Span::default(), &printed)
                && job.spec.is_ok()
                && let Some(side) = &mut job.side
            {
                side.told_beside = side.quoted.len() <= crate::report::BY_SHAPE.width;
                let mut kept = self.last_prints.borrow_mut();
                if kept.len() == KEPT {
                    kept.remove(0);
                }
                kept.push((print.clone(), job));
            }
        }
        (text, found)
    }

    /// Makes the refusal at `at`: `finding` gets `ty` as it is shown and the labels of `tele`, the fields of the record type that `ty` computes to. Returns the refusal and the shown type.
    #[cold]
    #[inline(never)]
    fn refused_by_the_fields_of<F: Into<crate::matter::Matter>>(
        &self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        (ty, tele): (&Val, &Tele),
        at: Span,
        finding: impl FnOnce(
            &Self,
            crate::matter::ShownTerm,
            Vec<crate::matter::NamedItem>,
            crate::matter::reason::Reason,
        ) -> F,
    ) -> (ElabError, Part) {
        let (shown, metas) = self.shown(cx, st, ty, false);
        let label = |it| self.label_named(&self.terms().name_str(it));
        let fields = tele.labels(st).into_iter().map(label).collect();
        let refusal = self.whose(&metas).finds(at, |reason| {
            finding(self, crate::matter::ShownTerm::of(&shown), fields, reason)
        });
        (refusal, shown)
    }

    /// The print of [`Self::shown`], of which nothing is kept, and the term that is shown, if one is. (For a tactic, which has a rule of its own for long terms.)
    fn shown_with_its_term(
        &self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        v: &Val,
        decided: bool,
    ) -> (Part, ShownMetas, Option<TmId>) {
        let written = WrittenHere::of_values(cx.k.env());
        match self.ready_to_show(cx, st, None, v, decided, &written) {
            Ok((t, mut found)) => {
                // (as `Cx::show_term` prints it, and with the names that the print gave the context's variables)
                let (mut texts, names) = cx.show_terms_naming(st, self, &[t], &[], false);
                let (text, _) = texts.pop().expect("a text for the term");
                found.not_in_scope =
                    names.not_in_scope_in(&text, &|l| cx.made_for(self, l), &|l| {
                        cx.blank_that_binds(self.terms(), l)
                    });
                found.names = Some(Rc::new(names));
                (text, found, Some(t))
            }
            Err((words, _)) => (words, ShownMetas::default(), None),
        }
    }

    /// The two values that one refusal holds against each other, each made ready as [`Elab::shown`] does, and BOTH PRINTED BY ONE
    /// ASSIGNMENT OF NAMES ([`Cx::show_terms_naming`]). Printed one by one, a name that only one of them shows (an item that the
    /// header brings) was kept from the context's variables in that one alone, and one name stood for two variables.
    /// `capped`: stop printing each at a message's cap, and fill in each side's `printed` (its term
    /// and every level's name) and `unnamed_hyps`. The two are read back in the order given, before either is printed; printing
    /// counts no step. `ty`: the type of the two, if they are terms and the caller has it ([`read_back_to_show_at`]).
    pub(crate) fn shown_together(
        &self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        ty: Option<Val>,
        sides: [&Val; 2],
        decided: bool,
        capped: bool,
    ) -> [(Part, ShownMetas); 2] {
        let (sides, _) = self.shown_together_naming(cx, st, ty, sides, decided, capped, &[], &[]);
        sides
    }

    /// [`Elab::show_two_vals_metas_capped`] of `sides`, and with them the types `more`, values over `cx` too, all printed by one assignment of names.
    /// Of each of `more`: its term and its print, or `None` where antt does not write it out.
    pub(crate) fn shown_together_with(
        &self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        sides: [&Val; 2],
        more: &[Val],
    ) -> ShownWith {
        self.shown_together_naming(cx, st, None, sides, true, true, &[], more)
    }

    /// [`Elab::shown_together`]; `named`: metavariables that are shown as the variable at the level beside each; `more`: as in [`Elab::shown_together_with`].
    fn shown_together_naming(
        &self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        ty: Option<Val>,
        sides: [&Val; 2],
        decided: bool,
        capped: bool,
        named: &[(antt_terms::syntax::MetaId, Lvl)],
        more: &[Val],
    ) -> ShownWith {
        let as_named = |t: TmId| {
            if named.is_empty() {
                return t;
            }
            let (ts, depth) = (self.terms(), cx.k.lvl().0);
            // (uncounted: the walk is bounded by the nodes of a term that has just been read back)
            let uncounted = &mut termmap::Uncounted::in_a_task(self.seen.stack());
            termmap::map_nodes(ts, uncounted, t, 0, false, &mut |_, under, node| {
                let (mut head, mut n) = (node, 0);
                while let Tm::App(f, _) = ts.get(head) {
                    (head, n) = (f, n + 1);
                }
                let Tm::Meta(m) = ts.get(head) else {
                    return None;
                };
                let (_, l) = named.iter().find(|(w, _)| *w == m)?;
                (n == self.metas.entry(m).arity)
                    .then(|| ts.add(Tm::Var(antt_terms::syntax::Ix(depth + under - 1 - l.0))))
            })
        };
        // (the first side alone: in the second, what the call has, a blank is what the call writes)
        let written = WrittenHere::of_values(cx.k.env());
        let [first, second] = sides.map(|v| self.ready_to_show(cx, st, ty, v, decided, &written));
        let mut ready = [first.map(|(t, found)| (as_named(t), found)), second];
        if let [Ok((one, _)), Ok((other, _))] = &mut ready {
            let both = [*one, *other];
            [*one, *other] =
                shown_as_variables::spelled_alike(self.terms(), self.seen.stack(), both);
        }
        let more: Vec<Option<TmId>> = (more.iter())
            .map(|v| {
                self.ready_to_show(cx, st, None, v, false, &written)
                    .ok()
                    .map(|(t, _)| t)
            })
            .collect();
        // (A side that is too large to write out is printed as far as it was written out, where the sides are printed under a cap. Nothing else is done
        // with that term.)
        let printed_of = |side: &Result<(TmId, ShownMetas), (Part, Option<TmId>)>| match side {
            Ok((t, _)) => Some(*t),
            Err((_, so_far)) => so_far.filter(|_| capped),
        };
        let of_the_sides = ready.iter().filter_map(printed_of).count();
        let terms: Vec<TmId> = (ready.iter().filter_map(printed_of))
            .chain(more.iter().flatten().copied())
            .collect();
        let hyps: Vec<Lvl> = (cx.unnamed_hyp_levels().into_iter()).collect();
        let (mut texts, names) = cx.show_terms_naming(st, self, &terms, &hyps, capped);
        // (a text that is cut writes every implicit argument of the leaf in which it is cut (`antt_text::show`); so both sides are written in
        // full, or the first place where the two texts differ could be an argument that only one of them writes)
        let cut = |text: &Part| text.print().ends_with(antt_text::print::CUT_MARKER);
        // (of the two sides alone: that one of `more` is cut is no ground to write the sides otherwise)
        if capped && texts[..of_the_sides].iter().any(|(text, _)| cut(text)) {
            for (text, _) in &mut texts[..of_the_sides] {
                *text =
                    std::mem::replace(text, Part::Words("".into())).with_every_implicit_written();
            }
        }
        if let [(one, _), (other, _)] = &mut texts[..of_the_sides] {
            Part::tell_apart(one, other, |one, other| one.print() == other.print());
        }
        let mut texts = texts.into_iter();
        let by = Rc::new(names);
        let names = &*by;
        let sides = ready.map(|side| match side {
            Ok((t, mut found)) => {
                let (text, named) = texts.next().expect("a text for each term");
                found.not_in_scope =
                    names.not_in_scope_in(&text, &|l| cx.made_for(self, l), &|l| {
                        cx.blank_that_binds(self.terms(), l)
                    });
                found.names = Some(by.clone());
                self.keep_for_its_head(cx, st, (&text, t), names);
                if capped {
                    found.unnamed_hyps = named.into();
                    found.printed.push((t, names.clone()));
                    found.keep_printed(&self.metas.numbers(), &text.print(), |p| {
                        self.metas.level_meta_legend(*p).name.to_string()
                    });
                }
                (text, found)
            }
            // (A message prints such a term up to the first part that was not reached: `message::antt_syntax::part`. A report does not list a copy that holds such a part
            // among its terms. Where the print's cap comes first the copy holds none, and is listed as any term that the printer has cut.)
            Err((_, Some(_))) if capped => {
                let (text, _) = texts.next().expect("a text for each term");
                (text, ShownMetas::default())
            }
            Err((words, _)) => (words, ShownMetas::default()),
        });
        let more = (more.into_iter())
            .map(|one| one.map(|t| (t, texts.next().expect("a text for each term").0)))
            .collect();
        (sides, more)
    }

    /// `v` read back and made legible, with what it shows; or, where it is not shown, the words that stand for it, and the term as far as it was written out, if that is why
    /// ([`read_back_as_far_as_it_goes`]).
    /// `decided`: also look for written placeholders a comparison solved (a second, counted read-back, so only for a message
    /// that can carry the legend). `ty`: the type of `v`, if it is a term and the caller has it ([`read_back_to_show_at`]).
    /// `written`: what the text writes in `cx` for what it cannot write, one for all the values of a message.
    fn ready_to_show(
        &self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        ty: Option<Val>,
        v: &Val,
        decided: bool,
        written: &WrittenHere,
    ) -> Result<(TmId, ShownMetas), (Part, Option<TmId>)> {
        if *v == Val::NONE {
            return Err((crate::message::words(SHOWN_FOR_A_PRETYPE), None));
        }
        let t = (cx.written_out_or_naming_lets(st, self, ty, *v))
            .map_err(|so_far| (crate::message::words(NOT_SHOWN), Some(so_far)))?;
        let t = tidy::tidy(self, &cx.k, st, t);
        let t = cx.put(self, st, written, true, (cx.k.lvl().0, t));
        let mut found = ShownMetas::default();
        found.note(&self.metas, self.terms(), t);
        let kept = self.metas.decided_placeholders();
        if decided && !kept.is_empty() {
            // (the legible read-back has looked through every solved metavariable; this one keeps
            // the decided placeholders as metavariables, so each appears where the value shown
            // holds its solution)
            if let Some(through) = read_back_to_show(&cx.k, st, *v, kept) {
                self.metas
                    .decided_placeholders_in(self.terms(), through, &mut found.decided);
            }
        }
        let t = self.as_shown(st, t);
        // (the term as printed: an earlier case read back as what it computes to can bring in
        // holes of its own, listed after the others; and the hidden entries standing for holes)
        found.note(&self.metas, self.terms(), t);
        found.form = self.form_shown(cx, written, t);
        Ok((t, found))
    }

    /// The refusal: `what`, at `span`, mentions `open`.
    #[cold]
    #[inline(never)]
    fn not_fit_for_the_kernel(
        &self,
        open: meta::Undetermined,
        span: Span,
        what: &str,
    ) -> ElabError {
        use crate::matter::cannot_infer::{Finding, Mentioned};
        use crate::matter::{NotYet, Outstanding};
        let refusal = |mentions| {
            let what = NotYet::of(Outstanding::WhatIsToBeDetermined, what.into());
            let finding = Finding::TermForTheKernelMentionsSomethingOpen {
                what: Box::new(what),
                mentions: Box::new(mentions),
            };
            ElabError::of(span, finding)
        };
        match open {
            meta::Undetermined::Meta(m) => {
                let through = self.metas.came_through.take();
                let on = through.map_or(Vec::new(), |g| self.metas.waits_on(g));
                let m = *(on.iter().find(|b| !self.metas.is_hole(**b)))
                    .or(on.first())
                    .unwrap_or(&m);
                let origin = &self.metas.entry(m).origin;
                // (what the text SHOWS is the metavariable of a term that waits, not what that waits for)
                let mentions = match through {
                    Some(g) => Mentioned::ATermThatWaits {
                        undetermined: self.undetermined_as_data(g),
                    },
                    None if matches!(origin, meta::Origin::Hole { .. }) => Mentioned::AHole {
                        which: self.open(m),
                    },
                    None => Mentioned::AMetavariable {
                        which: self.open_by_its_own_origin(m),
                        decided_by: self.what_decides(open),
                    },
                };
                // (not place_of: the words give m's own description, and the place must match them)
                let place = error::Related::Introduced {
                    name: self.metas.shown(m),
                    describe: self.describes(origin),
                    at: origin.site(),
                };
                refusal(mentions).about(m).with_related(vec![place])
            }
            meta::Undetermined::Level(p) => {
                let lines = self.toks.lines(self.src);
                let place = self.level_place(&lines, p).1;
                let origin = self.metas.level_origin(p);
                let mentions = Mentioned::ALevel {
                    which: self.first_open_as_data(open),
                    a_part_of: (origin.refined_from.or(origin.of_the_hole)).map(|of| self.open(of)),
                    decided_by: self.undetermined_level_as_data(p).1,
                };
                refusal(mentions).about_a_level(p).with_related(vec![place])
            }
        }
    }

    /// Whether something open stands in `t`. A solved metavariable is looked through, so `t` need not be zonked.
    pub(crate) fn holds_something_open(&self, t: TmId) -> bool {
        self.looked_at_quietly(|metas, ts| metas.something_is_open_but_in(ts, t, &|_| false))
    }

    /// Runs `look` and returns its answer, then restores `came_through`, which `look` may set.
    pub(crate) fn looked_at_quietly<R>(&self, look: impl FnOnce(&meta::MetaCxt, &Terms) -> R) -> R {
        let before = self.metas.came_through.get();
        let found = look(&self.metas, self.terms());
        self.metas.came_through.set(before);
        found
    }

    /// The edit that decides the level metavariable `p`.
    fn level_decided_by(&self, p: antt_terms::level::LevelParam) -> crate::message::Parts {
        let o = self.metas.level_origin(p);
        if let Some(of) = o.refined_from.or(o.of_the_hole) {
            // (the level of a part of a refined type metavariable, or that at which a hole stands for a type: decided where that one is)
            return self.decided_by(of, true).into();
        }
        let edit = if o.written_as_a_blank {
            match o.head.is_empty() {
                true => "write the level".to_string(),
                false => "write the type".to_string(),
            }
        } else if o.param.is_empty() {
            // (of a form that takes no level argument)
            "write the level arguments of what is written there, or an `elim`'s motive, `elim e as (λ _. Type ℓ) [ … ]`".to_string()
        } else if let Some(con) = &o.stated_by {
            format!(
                "put `{con} …` where its data type is known (a signature, an argument of known type, a typed `let`)",
                con = crate::names::written(con)
            )
        } else {
            format!(
                "give `{head}` its level arguments, `{head} {levels}`{} (all of them, in the order of its level parameters)",
                self.in_brackets_if_projected(o.site),
                head = (o.item.and_then(|item| self.item_to_write(item)))
                    .unwrap_or_else(|| crate::names::written(&o.head).into_owned()),
                levels = crate::names::braces("…")
            )
        };
        edit.into()
    }

    /// The edit that decides the unsolved metavariable `m` ([`Elab::undetermined_as_data`]).
    /// Pass `mentioned` when the sentence's "it" is not `m` ("X is not yet determined — it mentions
    /// ?1 (…): …"): the edit then reads "give that argument as …" where it would read "give it as …".
    fn decided_by(
        &self,
        m: antt_terms::syntax::MetaId,
        mentioned: bool,
    ) -> impl Into<crate::message::Parts> + use<> {
        let whole = |of: antt_terms::syntax::MetaId| {
            let mut part = &self.metas.entry(of).origin;
            while let meta::Origin::Pruned { from, .. }
            | meta::Origin::Refined { from, .. }
            | meta::Origin::Projected { from, .. } = part
            {
                part = &self.metas.entry(*from).origin;
            }
            part
        };
        let own = &self.metas.entry(m).origin;
        let root = whole(m);
        // (a part's own description names another argument too: the edit then says which it gives)
        let part = mentioned && own.describe() != root.describe();
        let edit = match root {
            meta::Origin::Implicit {
                head, binder, site, ..
            } => {
                let it = if part {
                    format!(
                        "the implicit argument {binder} of `{head}` in full,",
                        binder = binder.shown(),
                        head = crate::names::shown(&head)
                    )
                } else if mentioned {
                    "that argument".to_string()
                } else {
                    "it".to_string()
                };
                let how = self.how_to_give(root);
                // the implicits inserted beside it that are unsolved too: said now, where each would
                // otherwise cost a check of its own (`f {A} {B} (λ x. …)`: first `{A}`, then `{B}`)
                let mut beside: Vec<String> = (0..self.metas.len() as u32)
                    .map(antt_terms::syntax::MetaId)
                    .filter(|&k| self.metas.is_open(k))
                    .filter_map(|k| match whole(k) {
                        meta::Origin::Implicit {
                            head: h,
                            binder: b,
                            site: s,
                            ..
                        } if (h, s) == (head, site) && b != binder => Some(b.shown()),
                        _ => None,
                    })
                    .collect();
                // (an argument that is open in several parts is named once)
                let mut told: crate::hash::Set<String> = crate::hash::Set::default();
                beside.retain(|it| told.insert(it.clone()));
                let also = match beside.as_slice() {
                    [] => String::new(),
                    [one] => {
                        format!(
                            " ({one} beside it is not determined yet either, and may need the same)"
                        )
                    }
                    many => format!(
                        " ({} beside it are not determined yet either, and may need the same)",
                        many.join(", ")
                    ),
                };
                let brackets = self.in_brackets_if_projected(*site);
                format!("give {it} {how}{brackets}{also}")
            }
            // (a constructor's implicit field is written like a function's implicit argument: after
            // the fields that come before it, and with the constructor first when it is an
            // operator applied in operator form, `x ∷ xs`)
            meta::Origin::Field { con, field, .. } => {
                let it = if part {
                    format!(
                        "the implicit field {field} of constructor `{con}` in full,",
                        field = field.shown(),
                        con = crate::names::shown(&con)
                    )
                } else if mentioned {
                    "that field".to_string()
                } else {
                    "it".to_string()
                };
                format!("give {it} {}", self.how_to_give(root))
            }
            // (a reader of the advice alone cannot tell which one is meant, unless it has the place)
            meta::Origin::Hole { span } => match self.place_of_the_token(*span) {
                Some(at) => return crate::m!["fill the hole at ", at, " first"],
                None => "fill that hole first".to_string(),
            },
            meta::Origin::Placeholder { span } => match self.place_of_the_token(*span) {
                Some(at) => {
                    return crate::m!["replace the `_` at ", at, " with the term it stands for"];
                }
                None => "replace that `_` with the term it stands for".to_string(),
            },
            meta::Origin::ConType {
                con, short: true, ..
            } => format!(
                "write a λ that gives `{con}` its missing arguments and dimensions",
                con = crate::names::shown(&con)
            ),
            meta::Origin::ConType { site, .. }
                if let Some((_, Some(con))) = self.metas.of_a_block.get(site) =>
            {
                format!(
                    "for the block's own parameter write the bare name `{con}`, for another bind the term with a typed `let`"
                )
            }
            meta::Origin::ConType { con, site, .. } if self.metas.as_a_function.contains(site) => {
                format!(
                    "`{con}` is short of arguments: write its λ where its data type is known, or state its function type with no blank",
                    con = crate::names::shown(&con)
                )
            }
            meta::Origin::ConType { con, .. } => format!(
