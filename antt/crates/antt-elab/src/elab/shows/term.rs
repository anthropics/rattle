// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Words on terms (spec §4.2 to §4.8): hints for refusals, and the records of holes.
use super::determined::How;
use super::error::{ElabError, ElabErrorKind as EK};
use super::{Cx, Elab, Goal, KernelRef, View, view, view_unless_defined};
use super::{FaceIs, PFace};
use crate::ast::{Arg, Head, ImplicitBinder, LamBinder, Tm, TmRef};
use crate::elab::shows::kcx::*;
use crate::matter::{
    ShownTerm, constructor_of_wrong_type, depends_on_unadmitted, expected_function_type,
    expected_record, type_mismatch, unsupported,
};
use crate::report::{Note, NoteKind};
use crate::span::Span;
use antt_terms::syntax::{Name, SortRef, Tm as K, TmId};

/// The largest numeral that may be checked against a data type shaped like the natural numbers
/// (spec §4.5 "numerals"). The term is that many constructors deep. The bound is near where
/// `antt_terms::STACK_BYTES` of stack ends, for the kernel's check and for read-back.
pub(super) const UNARY_NUMERAL_MAX: u64 = 700_000;

/// Which of a type's leading binders its declaration has in `{ }` or `⦃ ⦄` (spec §4.11). A type does not show that, so whoever checks a part against the same type hands it on.
pub(crate) type Positions<'p> = &'p [Option<ImplicitBinder>];

impl<'a> Elab<'a> {
    // ------------------------------------------------------------------ types

    /// Adds advice to `refusal` if it says that `a` in `a [ φ ↦ u ]`, an application or a variable's or definition's name, is no type.
    #[cold]
    #[inline(never)]
    pub(super) fn of_what_is_restricted(&self, a: TmRef, mut refusal: ElabError) -> ElabError {
        if refusal.span == self.span(a)
            && matches!(refusal.kind, EK::ExpectedType)
            && matches!(
                self.ast.get(a),
                Tm::App(..) | Tm::Head(Head::Local(_) | Head::Global(..) | Head::Where(_))
            )
        {
            (refusal.message).advise_perhaps(crate::matter::scope::A_SYSTEM_AS_AN_ARGUMENT);
        }
        refusal
    }

    // ------------------------------------------------------------------ checking

    /// Adds to `refusal`, which lies in the text or type `e`, the hint of the innermost application that has one. [`Self::cut_off_by_a_call`]'s advice replaces the refusal's own.
    #[cold]
    #[inline(never)]
    pub(super) fn perhaps_left_by_a_call(&self, mut e: TmRef, refusal: &mut ElabError) {
        let (at, mut hint, mut parts) = (refusal.span, None, Vec::new());
        let (mut elims, mut instead) = (Vec::new(), None);
        let holds = |t: &&TmRef| self.span(**t).start <= at.start && at.end <= self.span(**t).end;
        // (false: `e` is the function of the application above it)
        let mut is_whole = true;
        loop {
            let ahead = self.ahead_of_an_elim.get(&self.node_key(e));
            elims.extend(ahead.map(|ahead| (e, &**ahead)));
            hint = (is_whole.then(|| self.left_by_a_call(e, refusal)).flatten())
                .or_else(|| self.a_call_is_applied(e, refusal))
                .or_else(|| {
                    (elims.iter()).find_map(|&it| self.given_to_a_hypothesis(e, it, refusal))
                })
                .or(hint);
            instead = instead.or_else(|| self.cut_off_by_a_call(e, refusal));
            parts.clear();
            self.ast.children(e, &mut parts);
            let Some(&part) = parts.iter().find(holds) else {
                break;
            };
            is_whole = !matches!(self.ast.get(e), Tm::App(f, _) if *f == part);
            e = part;
        }
        if let Some(hint) = hint.filter(|_| refusal.blames_the_text())
            && !refusal.words().contains(&hint[" — ".len()..])
        {
            // (the hint `(name …)` corrects the tactic's advice on how to call it, so it goes after that advice)
            match hint.ends_with(" …)`") && refusal.message.advice().is_some() {
                true => refusal.message.advise(hint[" — ".len()..].to_string()),
                false => refusal.hint(hint),
            }
        }
        if let Some(advice) = instead.filter(|it| !refusal.words().contains(it)) {
            refusal.message = refusal.message.without_the_advice();
            refusal.message.advise(advice);
        }
    }

    /// The advice for the application `e`, if its head is a call that ends in a word and a name with no `)` next, `rw e at f`, and `refusal` is that call's: the type of `f` is not determined.
    fn cut_off_by_a_call(&self, e: TmRef, refusal: &ElabError) -> Option<String> {
        use crate::tactic::Place;
        let &Tm::App(call, _) = self.ast.get(e) else {
            return None;
        };
        let Tm::Tactic {
            tactic,
            shape,
            args,
            ..
        } = self.ast.get(call)
        else {
            return None;
        };
        let crate::scope::GlobalKind::Tactic(shapes, _) = self.seen.row(*tactic).kind else {
            return None;
        };
        let [.., Place::Word(word), Place::Term] = shapes.get(*shape as usize)?.places else {
            return None;
        };
        let (last, code) = (*args.last()?, refusal.message.matter()?.code());
        let name = self.name_as_written(last)?;
        let after = self.src.get(self.span(last).end as usize..)?;
        (matches!(self.ast.get(last), Tm::Head(_))
            && code.ends_with("-what-it-rewrites-is-not-determined")
            && refusal.span.start == self.span(call).start
            && !after.trim_start().starts_with(')'))
        .then(|| format!("`{word}` takes one item, here `{name}`: if what follows belongs to it, put the term in parentheses, `{word} ({name} …)`"))
    }

    /// The hint for the application `e`, if `form` is an `elim [ … ]` with no scrutinee, the head of `e` is a hypothesis that a case names at a constructor with no recursive field that is a function, and `refusal` is a mismatch at the argument that stands
    /// where the form's type has an implicit position.
    fn given_to_a_hypothesis(
        &self,
        e: TmRef,
        (form, ahead): (TmRef, Positions<'_>),
        refusal: &ElabError,
    ) -> Option<String> {
        use antt_terms::data::FieldKind;
        let (
            &Tm::App(mut head, Arg::Explicit(argument)),
            Tm::Elim {
                scrut: None, cases, ..
            },
        ) = (self.ast.get(e), self.ast.get(form))
        else {
            return None;
        };
        if refusal.kind != EK::TypeMismatch || refusal.span != self.span(argument) {
            return None;
        }
        let mut before = 0;
        while let Tm::App(f, _) = self.ast.get(head) {
            (head, before) = (*f, before + 1);
        }
        let Tm::Head(Head::Local(x)) = self.ast.get(head) else {
            return None;
        };
        let (case, h) = cases.iter().find_map(|case| {
            case.pats.iter().find_map(|p| match p.pattern() {
                crate::ast::Pat::Hyp(_, h) if self.binder_id(*h) == *x => Some((case, *h)),
                _ => None,
            })
        })?;
        let crate::ast::PatHead::Con(heads) = &case.con else {
            return None;
        };
        let all_direct = |c: &crate::ast::GlobalId| match self.seen.row(*c).kernel {
            KernelRef::Con(c) => self.data_read(c.data).is_some_and(|data| {
                let a_function = |it: &_| matches!(it, FieldKind::Rec { arity: 1.., .. });
                !data.con(c).kinds.iter().any(a_function)
            }),
            _ => false,
        };
        heads.iter().all(all_direct).then_some(())?;
        // (a direct field's hypothesis takes the arguments after the matched one)
        let implicit = ahead.get(1 + before)?.as_ref()?;
        let (h, shown) = (crate::names::shown(self.text(h)), implicit.shown());
        let earlier = if before > 0 { " …" } else { "" };
        Some(match implicit.instance {
            true => format!(
                " — `{h}` is a variable: give it `{shown}` as an explicit argument (bind `{shown}` in this case's λ, and pass that name)"
            ),
            false => format!(
                " — `{h}` is a variable: give it `{shown}` as an explicit argument, as in `{h}{earlier} _ …`"
            ),
        })
    }

    /// The hint for the application `e`, if `refusal` is that its head, a tactic's call, takes no such argument: `rw e at h ?`.
    fn a_call_is_applied(&self, e: TmRef, refusal: &ElabError) -> Option<String> {
        let &Tm::App(call, Arg::Explicit(next)) = self.ast.get(e) else {
            return None;
        };
        let (at, next, code) = (
            self.span(call),
            self.span(next),
            refusal.message.matter()?.code(),
        );
        let written = self.written_briefly(at);
        (matches!(self.ast.get(call), Tm::Tactic { .. })
            && matches!(code, "applied-at-no-function-type" | "dimension-expected")
            && (refusal.span.start == at.start || refusal.span == next)
            && !written.is_empty())
        .then(|| format!(" — the call `{written}` is a whole term, and takes nothing after it: to see its type, write `let k = {written} in ?`"))
    }

    /// The hint for a tactic's bare name among the arguments of an application or a call, `suc search lem`. That the next argument may have been meant for it: for a refusal of the
    /// application or of that argument; of the call, unless the function has a place for every argument; of a later argument, if it has too few places.
    /// Else how to give it a list: where the tactic itself refused, unless its goal was undetermined.
    fn left_by_a_call(&self, mut e: TmRef, refusal: &ElabError) -> Option<String> {
        let (at, by) = (refusal.span, refusal.message.matter());
        let its_own = (by.and_then(|it| it.by_a_tactic()))
            .is_some_and(|by| by.class() != crate::matter::Class::NotDeterminedYet);
        let (begins, mut last_first) = (self.span(e).start, Vec::new());
        while let Tm::App(f, arg) = self.ast.get(e) {
            if let Arg::Explicit(a) = arg {
                last_first.push(*a);
            }
            e = *f;
        }
        let given = last_first.len();
        if let Tm::Tactic { args, .. } = self.ast.get(e) {
            last_first.extend(args.iter().rev());
        }
        let (mut next, mut found, mut at_an_argument) = (None, None, false);
        let mut a_list = None;
        for a in last_first {
            let whole = self.span(a);
            if let Tm::Tactic { tactic, args, .. } = self.ast.get(a)
                && let crate::scope::GlobalKind::Tactic(shapes, _) = self.seen.row(*tactic).kind
                && args.is_empty()
                && shapes.len() > 1
                && let Some(before) = self.src.get(..whole.start as usize)
                && !before.trim_end().ends_with('(')
                // (a statement of a `do` block, whose operator is not written)
                && self.span(e) != whole
            {
                if its_own && at == whole {
                    let name = self.written_at(whole);
                    a_list = Some(format!(
                        " — to give `{name}` a list here, put the call in parentheses, `({name} …)`"
                    ));
                }
                found = next.map(|next| (whole, next)).or(found);
            }
            next = (!matches!(self.ast.get(a), Tm::Tactic { args, .. } if args.is_empty()))
                .then_some(a);
            // (a λ that is checked against a type that is no function type is refused at its binder)
            at_an_argument |= at == whole
                || (refusal.kind == EK::ExpectedFunctionType
                    && matches!(self.ast.get(a), Tm::Lam(..))
                    && (whole.start..whole.end).contains(&at.start));
        }
        let Some((call, next)) = found else {
            return a_list;
        };
        let (item, atom) = (self.written_briefly(self.span(next)), self.ast.get(next));
        let item = match item.ends_with('…') || item.contains(' ') && !matches!(atom, Tm::Tuple(_))
        {
            true => format!("({item})"),
            false => item,
        };
        let name = self.written_at(call);
        // (the function's signature has a place for each argument)
        let has_room = |g, passes| {
            let row = self.seen.row(g);
            let of_the_blocks = self.parameters_passed(&row, passes) as usize;
            let places = row.telescope.iter().skip(of_the_blocks);
            given <= places.filter(|p| p.is_none()).count()
        };
        let fits = match self.ast.get(e) {
            Tm::Head(Head::Global(g, passes)) => Some(has_room(*g, passes)),
            _ => None,
        };
        (at.start == begins
            || at == self.span(next)
            || (at == call && fits != Some(true))
            || (at_an_argument && at.start >= call.end && fits == Some(false)))
        .then(|| {
            format!(" — `{name}` is an argument here, so it takes nothing after it: if `{item}` was meant for it, write `({name} {item})`")
        })
        .or(a_list)
    }

    /// The innermost variable that the text here can name whose type is `ty`, where `ty` is the
    /// unsolved metavariable `m` applied to distinct variables, and `m` is one that a comparison may
    /// solve. A type written for that variable is compared with `ty`, and an equation of that shape
    /// is solved at once, so it determines `ty` too.
    pub(super) fn variable_of_undetermined_type(
        &self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        m: antt_terms::syntax::MetaId,
        ty: Val,
    ) -> Option<String> {
        if self.metas.is_hole(m) || self.metas.is_awaited(m) {
            return None;
        }
        // The variables that `v` applies `m` to, if it is `m` applied to distinct variables. (Read off
        // the value as it stands. Reading it back, or computing an argument that is still
        // postponed, would count steps. An argument not yet computed counts as no variable.)
        let applied_to = |st: &mut Reader<'_, '_>, v: Val| {
            let View::Flex(n, call) = view(st, v) else {
                return None;
            };
            if n != m {
                return None;
            }
            let mut variables = Vec::new();
            for frame in st.spine(call).frames {
                let l = st
                    .var_lvl(frame.argument()?)
                    .filter(|l| !variables.contains(l))?;
                variables.push(l);
            }
            Some(variables)
        };
        let wanted = applied_to(st, ty)?;
        let names = cx.writable(self);
        (0..names.len()).rev().find_map(|level| {
            let name = names[level]?;
            let its = cx.k.lookup(st, (names.len() - 1 - level) as u32)?.ty;
            (applied_to(st, its).as_ref() == Some(&wanted))
                .then(|| self.terms().name_str(name).to_string())
        })
    }

    /// Whether this run was asked where the two types of a refusal at `span` differ.
    fn is_to_point_at(&self, span: Span) -> bool {
        (self.comparing.as_ref())
            .is_some_and(|sink| sink.point.borrow().as_ref().is_some_and(|it| it.0 == span))
    }

    /// A second run that was asked where the two types of this very refusal differ says so, and ends as a spent budget would. `ahead`: it is not known yet that they differ.
    fn point(
        &self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        (actual, expected): (&Val, &Val),
        (span, types): (Span, &[String; 2]),
        ahead: bool,
    ) {
        if let Some(sink) = self.comparing.clone()
            && (sink.point.borrow().as_ref()).is_some_and(|(at, its)| *at == span && its == types)
        {
            let heard = Some(self.point_at_the_refusal(cx, st, *actual, *expected, types));
            if ahead && !matches!(heard, Some(Some(_))) {
                return;
            }
            sink.pointed.replace(heard.flatten().flatten());
            antt_values::limit::limit(antt_values::Limit::Steps);
        }
    }

    /// The mode switch's complaint: `actual` where `expected` is wanted, with the solver's reason
    /// — or, for an n-cube's extension type on one side and n nested lines (Π over 𝕀) on the
    /// other, a type and a pretype (docs/kernel/extension-types.md §10 (c)) between which nothing
    /// coerces, the η-expansion that passes between them.
    pub(super) fn mismatch(
        &mut self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        actual: &Val,
        expected: &Val,
        why: &super::unify::UnifyError,
        span: Span,
    ) -> ElabError {
        // (either can be of any size: printed to a message's cap, but read back whole. The note lives to the end, since the
        // hint forces both types again; `two_types` notes the same once more, for its callers that hold no note)
        let _printing = self.deciding(|| super::FailedTypes {
            at: span,
            steps: st.steps(),
        });
        let (exp, act, shown_metas) = self.two_types(cx, st, expected, actual, span, true);
        let texts = (exp.print().into_text(), act.print().into_text());
        if self.is_to_point_at(span) {
            let types = [texts.0.clone(), texts.1.clone()];
            self.point(cx, st, (actual, expected), (span, &types), false);
        }
        use crate::matter::{Compared, SideIs};
        let (compared, are) = (Compared::Types, [SideIs::Expected, SideIs::Found]);
        let sides = [(are[0].words(), &*texts.0), (are[1].words(), &*texts.1)];
        let values = [*expected, *actual];
        let further = self.two_types_further_on(cx, st, [&texts.0, &texts.1], &shown_metas);
        let printed = &shown_metas.printed;
        // (where the universes differ, what the two compute to tells nothing)
        let universes = matches!(why, super::unify::UnifyError::SolutionUniverse { .. });
        if !universes {
            self.compute_sides_later(cx, st, span, compared.words(), sides, printed, values);
            self.the_sides_are(compared, are);
        }
        let a_cube_and_lines = self.line_vs_cube(cx, st, expected, actual);
        let shown: Vec<TmId> = shown_metas.printed.iter().map(|(t, _)| *t).collect();
        let both = <[TmId; 2]>::try_from(&shown[..]).ok();
        let levels = (both.filter(|_| matches!(why, super::unify::UnifyError::Mismatch)))
            .and_then(|both| self.levels_apart(both));
        let why = levels.as_ref().unwrap_or(why);
        let hint: super::error::Why = match a_cube_and_lines {
            // the finding's own hint comes first, in the solver's reason's place; then whose each shown `?N` is
            Some(_) => self.whose(&shown_metas).into(),
            // the solver's reason comes first, then whose each shown `?N` is that the reason has not named
            None => self.because_and_whose(why, &shown_metas),
        };
        let suggested = self.what_the_two_types_suggest(cx, st, values, both, span);
        if suggested.apart {
            // (where the two are types of different kinds, computing `a ≡ b` to `Path A a b` tells nothing)
            self.leave_as_quoted(suggested.an_equation);
        }
        // (where neither type was written out there is nothing to look through; no unfolding changes a level)
        let shut = match (
            suggested.apart || levels.is_some() || universes,
            shown.is_empty(),
        ) {
            (true, _) => super::error::Legend::default(),
            (false, true) => self.shut_among_all_mentioned(cx),
            (false, false) => self.shut_here((cx, cx.k.theory()), &shown, suggested.of_numbers),
        };
        let shut = suggested.hint.then(shut);
        // (a type that was written out whole is among `printed`; one that was written out only so far is a term all the same)
        let terms = [&exp, &act]
            .iter()
            .all(|side| matches!(side, crate::message::Part::Term(_)));
        // (no part at all where there is nothing to say: an empty string among a message's parts can take another's plain reading)
        let so_far = match terms && shown_metas.printed.len() < 2 {
            true => crate::m![super::quoted_so_far()],
            false => crate::message::Parts::default(),
        };
        let refusal =
            self.noting_what_has_holes(cx, st, &shown_metas, (None, values), hint, |hint| {
                let refusal =
                    hint.then(shut.clone())
                        .finds(span, |reason| type_mismatch::Finding::OfATerm {
                            expected: ShownTerm::of(&exp),
                            actual: ShownTerm::of(&act),
                            a_cube_and_lines,
                            reason,
                            quoted_so_far: !so_far.is_empty(),
                        });
                match &further {
                    _ if levels.is_some() || universes => {
                        refusal.with_sides_as_data(Some(exp.clone()), Some(act.clone()))
                    }
                    Some(further) => {
                        refusal.with_sides_that_part_further_on(exp.clone(), act.clone(), further)
                    }
                    None => refusal.with_sides(Some(exp.clone()), Some(act.clone())),
                }
            });
        self.with_what_was_looked_up(cx, st, values, refusal)
    }

    /// If one of the two types is an n-ary extension type and the other begins with at least n
    /// Πs over `𝕀`, that n (for the η-expansion hint of a line/cube mismatch).
    fn line_vs_cube(&self, cx: &Cx, st: &mut Reader<'_, '_>, a: &Val, b: &Val) -> Option<usize> {
        let arity = |st: &mut Reader<'_, '_>, v: &Val| match view(st, *v) {
            View::Ext(node) => Some(st.m.binds(node)),
            _ => None,
        };
        // whether `v` starts with n Π-over-𝕀 binders (instantiating each at a fresh dimension)
        // whose body is not itself an n-ary extension type (then the λ-advice would be wrong: the
        // user under-applied a function INTO the cube rather than confusing line and cube)
        let n_lines = |st: &mut Reader<'_, '_>, v: &Val, n: usize| {
            let (mut cx2, mut ty) = (cx.clone(), *v);
            for _ in 0..n {
                let View::Pi { name, dom, cod } = view(st, ty) else {
                    return false;
                };
                if !matches!(view_unless_defined(st, dom), View::IType) {
                    return false;
                }
                cx2 = cx2.bind_hidden(st, name, dom);
                let x = self.last_entry(&cx2, st);
                ty = st.inst(cod, x);
            }
            !matches!(view(st, ty), View::Ext(m) if st.m.binds(m) == n)
        };
        if let Some(n) = arity(st, a)
            && n_lines(st, b, n)
        {
            return Some(n);
        }
        if let Some(n) = arity(st, b)
            && n_lines(st, a, n)
        {
            return Some(n);
        }
        None
    }

    /// `e`, a node of the arena in hand, with that arena.
    pub(crate) fn node_key(&self, e: TmRef) -> (usize, TmRef) {
        (std::ptr::from_ref(self.ast) as usize, e)
    }

    /// Moves a boundary refusal's two sides to the place that it points at. For `e` in `λ ī x̄. e`, where the cube takes `ī` alone and
    /// `sides` are elements of its family `ty` on a face: returns `cx`, the face's context, extended by `x̄`, `ty` at them, and each side applied to them. So on that face what
    /// the refusal quotes has the type of the place. `None`, and the sides stay as they are, if a binder is a pattern or the binders stop inside a cube's dimensions.
    pub(super) fn at_the_further_binders(
        &self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        mut further: &[LamBinder],
        mut ty: Val,
        mut sides: [Val; 2],
    ) -> Option<(Cx, Val, [Val; 2])> {
        if further.is_empty() {
            return None;
        }
        let token = |b: &LamBinder| match b {
            LamBinder::Name(tok) | LamBinder::Anon(tok) | LamBinder::Typed { name: tok, .. } => {
                Some((*tok, matches!(b, LamBinder::Anon(_))))
            }
            _ => None,
        };
        let mut cx = cx.clone();
        while let Some(first) = further.first() {
            match view(st, ty) {
                View::Pi {
                    name: pi_name,
                    dom,
                    cod,
                } => {
                    if let View::PrfType(_) = view_unless_defined(st, dom) {
                        return None;
                    }
                    let (tok, anon) = token(first)?;
                    let (name, shown) = match anon {
                        true => (self.anon(), pi_name),
                        false => (self.name(tok), self.name(tok)),
                    };
                    cx = cx.bind_written(st, name, self.binder_id(tok), shown, dom, None);
                    let x = self.last_entry(&cx, st);
                    ty = st.inst(cod, x);
                    sides = sides.map(|side| st.m.app(side, x));
                    further = &further[1..];
                }
                View::Ext(node) => {
                    let arity = st.m.binds(node);
                    let dims = further.get(..arity)?;
                    let mut is = Vec::with_capacity(arity);
                    for b in dims {
                        let (tok, anon) = token(b)?;
                        let name = if anon { self.anon() } else { self.name(tok) };
                        cx = cx.bind_id(st, name, self.binder_id(tok), Val::INTERVAL);
                        is.push(self.last_entry(&cx, st));
                    }
                    ty = st.dims(node, &is);
                    let is = st.m.run_of(&is);
                    sides = sides.map(|side| st.m.ext_app(side, is, node));
                    further = &further[arity..];
                }
                _ => return None,
            }
        }
        Some((cx, ty, sides))
    }

    /// Adds each of `names`, the hypotheses that the message tells of, to `refusal.related` as not in scope: no text names one, so a
    /// term that shows it does not paste back.
    pub(super) fn with_unnamed_hyps(mut refusal: ElabError, names: &[String]) -> ElabError {
        (refusal.related).extend(names.iter().map(|h| super::error::Related::NotInScope {
            name: crate::names::shown(h).into_owned(),
        }));
        refusal
    }

    /// The entry the innermost binder of `cx` stands for (a fresh variable, dimension or
    /// cofibration variable), for instantiating a codomain closure at it.
    pub(super) fn last_entry(&self, cx: &Cx, st: &mut Reader<'_, '_>) -> Val {
        cx.k.value(st, 0)
    }

    /// The type of the field `f` of `t`, whose type `ty` is in head form.
    fn field_ty(&self, cx: &Cx, st: &mut Reader<'_, '_>, ty: Val, t: TmId, f: Name) -> Val {
        let (t, f) = (cx.k.lazy(st, t), st.m.name(&self.terms().name_str(f)));
        st.m.field_by_name(ty, t, f).expect("it has that field")
    }

    /// Is this spine headed by a constructor — for the constructor rule to check? A constructor
    /// SECTION counts standing alone (the rule peels its places off the expected type), not applied
    /// to arguments: that is its λ met by arguments, whose type would have to be inferred.
    pub(super) fn con_headed(&self, mut e: TmRef) -> bool {
        let mut applied = false;
        loop {
            match self.ast.get(e) {
                Tm::Head(Head::Con(_)) => return true,
                Tm::App(f, _) => {
                    applied = true;
                    e = *f;
                }
                Tm::OpApp {
                    op: Head::Con(_),
                    args,
                    ..
                } => return !applied || args.iter().all(Option::is_some),
                _ => return false,
            }
        }
    }

    /// How many EXPLICIT arguments the constructor spine `e` writes (named and level arguments
    /// aside; an operator application's operands count).
    pub(super) fn con_written_explicit(&self, mut e: TmRef) -> usize {
        let mut n = 0usize;
        loop {
            match self.ast.get(e) {
                Tm::App(f, a) => {
                    if matches!(a, Arg::Explicit(_)) {
                        n += 1;
                    }
                    e = *f;
                }
                Tm::OpApp { args, .. } => return n + args.iter().filter(|a| a.is_some()).count(),
                _ => return n,
            }
        }
    }

    /// The candidates for the constructor heading `e` (which [`Self::con_headed`] vouched for).
    pub(super) fn con_candidates(&self, mut e: TmRef) -> Vec<crate::ast::GlobalId> {
        loop {
            match self.ast.get(e) {
                Tm::App(f, _) => e = *f,
                Tm::Head(Head::Con(cs))
                | Tm::OpApp {
                    op: Head::Con(cs), ..
                } => return cs.clone(),
                _ => return Vec::new(),
            }
        }
    }

    /// The name and span of the constructor heading `e` (which [`Self::con_headed`] vouched for).
    pub(super) fn con_head(&self, mut e: TmRef) -> (String, Span) {
        loop {
            match self.ast.get(e) {
                Tm::App(f, _) => e = *f,
                Tm::Head(Head::Con(cs))
                | Tm::OpApp {
                    op: Head::Con(cs), ..
                } => return (self.constructor_as_written(cs, e), self.span(e)),
                _ => return ("?".to_string(), self.span(e)),
            }
        }
    }

    /// How each of `candidates`, if there are several, is written so that it alone is meant: behind its data type. One whose type cannot be named here is left out.
    #[cold]
    pub(super) fn behind_their_types(
        &self,
        cx: &Cx,
        candidates: &[crate::ast::GlobalId],
    ) -> Vec<crate::matter::NamedItem> {
        let behind = |c: &crate::ast::GlobalId| {
            let row = self.seen.row(*c);
            let KernelRef::Con(con) = row.kernel else {
                return None;
            };
            let data = self.data_read(con.data)?;
            let sort = self.said_in(cx, &data.sorts[data.con(con).sort as usize].name);
            let own = crate::names::written(antt_text::names::bare(row.name));
            (!sort.is_a_mark()).then(|| format!("{sort}.{own}"))
        };
        let several = candidates.iter().filter(|_| candidates.len() > 1);
        let each: std::collections::BTreeSet<String> = several.filter_map(behind).collect();
        each.iter().map(|it| self.named_so(it, None)).collect()
    }

    /// Is this a constructor section with places open (a λ: checked against a determined type by
    /// the core; synthesized, where it must be, through the constructor's function form)?
    fn open_con_section(&self, e: TmRef) -> bool {
        matches!(self.ast.get(e), Tm::OpApp { op: Head::Con(_), args, .. } if args.iter().any(Option::is_none))
    }

    /// A point constructor of ONE admitted data type, or a path constructor of one dimension of
    /// one, heading `e` in PREFIX form (`c a b`, not an operator application): its global, the
    /// explicit arguments written, its explicit fields, its dimensions.
    fn con_prefix_shape(&self, e: TmRef) -> Option<(crate::ast::GlobalId, usize, usize, usize)> {
        let (mut cur, mut written) = (e, 0usize);
        let cs = loop {
            match self.ast.get(cur) {
                Tm::App(f, a) => {
                    written += matches!(a, Arg::Explicit(_)) as usize;
                    cur = *f;
                }
                Tm::Head(Head::Con(cs)) => break cs,
                _ => return None,
            }
        };
        let [c] = cs.as_slice() else { return None };
        let gl = self.seen.row(*c);
        let KernelRef::Con(cref) = gl.kernel else {
            return None;
        };
        let dims = self.data_read(cref.data)?.con(cref).dims as usize;
        if dims > 1 {
            return None;
        }
        let nexp = gl.telescope.iter().filter(|p| p.is_none()).count();
        Some((*c, written, nexp, dims))
    }

    /// Has the constructor `c` a function form as an OPERATOR or in a
    /// section? — a POINT constructor of an admitted data type with at least one field.
    fn con_function_formable(&self, c: crate::ast::GlobalId) -> bool {
        let gl = self.seen.row(c);
        let KernelRef::Con(cref) = gl.kernel else {
            return false;
        };
        !gl.telescope.is_empty()
            && self
                .data_read(cref.data)
                .is_some_and(|d| d.con(cref).dims == 0)
    }

    /// A single formable point constructor in OPERATOR form with every place filled, heading `e`
    /// short of its fields — `a ⊞ b` for a constructor of three explicit fields, alone or applied
    /// to fewer further arguments than remain: a function head like the prefix form,
    /// applied by the spine's operator-application arm.
    fn con_op_short(&self, e: TmRef) -> bool {
        let (mut cur, mut written) = (e, 0usize);
        loop {
            match self.ast.get(cur) {
                Tm::App(f, a) => {
                    written += matches!(a, Arg::Explicit(_)) as usize;
                    cur = *f;
                }
                Tm::OpApp {
                    op: Head::Con(cs),
                    args,
                    ..
                } => {
                    let [c] = cs.as_slice() else { return false };
                    if args.iter().any(Option::is_none) || !self.con_function_formable(*c) {
                        return false;
                    }
                    written += args.len();
                    let nexp = self
                        .seen
                        .row(*c)
                        .telescope
                        .iter()
                        .filter(|p| p.is_none())
                        .count();
                    return written < nexp;
                }
                _ => return false,
            }
        }
    }

    /// `fields`, a record's, as data of a message.
    pub(crate) fn fields_as_data(&self, fields: &[Name]) -> Vec<crate::matter::NamedItem> {
        let one = |field: &Name| self.label_named(&self.terms().name_str(*field));
        fields.iter().map(one).collect()
    }

    /// Does the single-constructor form `e` STATE A TYPE OF ITS OWN where none is determined
    /// (§4.5)? — a point constructor of one admitted data type in prefix form (applied or
    /// bare), in operator form short of its fields, or a section of one: each synthesizes (its
    /// data type, the Π over its missing fields, or the arity error), so where it is checked
    /// against a type not yet determined it takes the mode switch a function application takes.
    /// (Not a path constructor, though one of one dimension synthesizes too: a text in which one
    /// waits for such a type to be determined, and then goes by it, is admitted, and the
    /// mode switch would decide the type at once.)
    fn con_states_own_type(&self, e: TmRef) -> bool {
        (self.con_prefix_shape(e)).is_some_and(|(.., dims)| dims == 0)
            || self.con_op_short(e)
            || matches!(self.ast.get(e), Tm::OpApp { op: Head::Con(cs), args, .. }
                if args.iter().any(Option::is_none)
                    && cs.len() == 1
                    && self.con_function_formable(cs[0]))
    }

    /// The first explicit field that `places` arguments do not reach, if an implicit field follows it.
    pub(super) fn missing_before_an_implicit_field(
        skeleton: &[Option<ImplicitBinder>],
        places: usize,
    ) -> Option<usize> {
        let explicit = skeleton.iter().enumerate().filter(|(_, p)| p.is_none());
        (explicit.map(|(k, _)| k).nth(places))
            .filter(|k| skeleton[*k..].iter().any(Option::is_some))
    }

    /// Adds the hint of [`Self::at_a_missing_field`] to the refusal of the call `e`, if an argument is a constructor that lacks an explicit field ahead of an implicit one: it may have
    /// decided a part of `e`'s type.
    #[cold]
    #[inline(never)]
    pub(super) fn beside_a_short_constructor(&self, refusal: ElabError, e: TmRef) -> ElabError {
        // (with each part: whether it is the head of an application)
        let mut todo = vec![(e, false)];
        while let Some((part, applied)) = todo.pop() {
            if !applied && self.con_states_own_type(part) && !self.open_con_section(part) {
                let (c, written) = (
                    self.con_candidates(part)[0],
                    self.con_written_explicit(part),
                );
                let fields = self.seen.row(c).telescope;
                if let Some(k) = Self::missing_before_an_implicit_field(fields, written) {
                    return self.at_a_missing_field(refusal, (c, part), k..=fields.len());
                }
            }
            match self.ast.get(part) {
                Tm::App(f, Arg::Explicit(a)) => todo.extend([(*f, true), (*a, false)]),
                Tm::App(f, _) => todo.push((*f, true)),
                Tm::OpApp { args, .. } => todo.extend(args.iter().flatten().map(|a| (*a, false))),
                _ => {}
            }
        }
        refusal
    }

    /// If one of the fields of `c` in `missing` is implicit, adds the hint that binders fill implicit fields too. `missing`: from the first missing field to the one that was refused.
    /// `name_at`: a text that `c` heads.
    #[cold]
    #[inline(never)]
    pub(super) fn at_a_missing_field(
        &self,
        mut refusal: ElabError,
        (c, name_at): (crate::ast::GlobalId, TmRef),
        missing: std::ops::RangeInclusive<usize>,
    ) -> ElabError {
        let fields = self.seen.row(c).telescope.iter().take(missing.end() + 1);
        if let Some(field) = fields.skip(*missing.start()).flatten().next()
            && refusal.kind == EK::TypeMismatch
        {
            let (c, field) = (self.con_head(name_at).0, field.shown());
            refusal.hint(format!(" — `{c}` lacks an explicit argument, so it also takes `{field}` as an argument: to leave `{field}` out, write a λ that gives `{c}` all its explicit arguments"));
        }
        refusal
    }

    /// The refusal of a constructor checked against something that is not a data type. `whole`: when the core peeled binders
    /// to reach `expected`, the unpeeled type and its context. It is shown instead, since `expected` may mention variables that the
    /// source does not bind.
    #[cold]
    #[inline(never)]
    pub(super) fn not_a_data_type(
        &mut self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        expected: &Val,
        whole: Option<(&Cx, &Val)>,
        candidates: &[crate::ast::GlobalId],
        (head, span): (TmRef, Span),
    ) -> ElabError {
        let (shown, metas) = match whole {
            Some((outer, whole)) => self.shown(outer, st, whole, false),
            None => self.shown(cx, st, expected, false),
        };
        let name = self.constructor_as_written(candidates, head);
        let owners = self.owners_of(cx, candidates);
        let stuck = self.waits_on(cx, st, *expected);
        let refl_at_a_path = self.refl_at_a_path(st, candidates, whole.or(Some((cx, expected))));
        self.whose(&metas)
            .then(stuck)
            .finds(span, |reason| {
                constructor_of_wrong_type::Finding::AtNoDataType {
                    constructor: Box::new(self.named_so(&name, None)),
                    of: owners,
                    expected: ShownTerm::of(&shown),
                    beneath_binders: whole.is_some(),
                    refl_at_a_path,
                    reason,
                }
            })
            .with_sides(Some(shown), None)
    }

    /// Whether `candidates` are `Prim.refl` alone, and `whole` is an extension type, as a path's is.
    fn refl_at_a_path(
        &self,
        st: &mut Reader<'_, '_>,
        candidates: &[crate::ast::GlobalId],
        whole: Option<(&Cx, &Val)>,
    ) -> bool {
        let of_id = |c: &crate::ast::GlobalId| match self.seen.row(*c).kernel {
            KernelRef::Con(con) => {
                (self.data_read(con.data)).is_some_and(|d| &*d.sorts[0].name == "Prim.Id")
            }
            _ => false,
        };
        candidates.iter().all(of_id)
            && whole.is_some_and(|(_, ty)| matches!(view(st, *ty), View::Ext(_)))
    }

    /// The name by which a refusal speaks of a constructor's candidates: the name as it is written at `node`, the head or the operator application
    /// that they stand in. A `use` line can rename a constructor (`use MA.{a1 as t}`), so a candidate's own name may be one that the
    /// reader did not write. In operator form the name is put together from its written parts, with a hole where an operand stands: `◌⊕◌` for
    /// `l ⊕ r`, and for the sections `(l ⊕◌)` and `(◌⊕ r)`. Where there is no text, or the name cannot be put together, it is the first candidate's own name. Either way it comes as a
    /// text writes it, escapes and all ([`crate::names::written`]), and a message states it as it is.
    pub(super) fn constructor_as_written(
        &self,
        candidates: &[crate::ast::GlobalId],
        node: TmRef,
    ) -> String {
        self.name_as_written(node).unwrap_or_else(|| {
            crate::names::written(self.seen.row(candidates[0]).name).into_owned()
        })
    }

    /// The name as it is written at `node`, a head or an operator application ([`Self::constructor_as_written`]). `None`: there is no text, or the name cannot
    /// be put together.
    pub(super) fn name_as_written(&self, node: TmRef) -> Option<String> {
        self.name_as_written_in(self.ast, node)
    }

    /// [`Self::name_as_written`] of a node of `ast`, which may be the arena of another member of the `mutual` block.
    pub(super) fn name_as_written_in(&self, ast: &crate::ast::Ast, node: TmRef) -> Option<String> {
        // (one word, without the brackets that a span may take in: more than that is no name)
        let word = |at: Span| {
            let w = self.written_at(at).trim_matches(['(', ')']);
            (!w.is_empty() && !w.contains(char::is_whitespace)).then_some(w)
        };
        match ast.get(node) {
            // (what stands at its place is another's text: a set's name at a member's, a statement at a `do` block's operator's)
            _ if ast.stands_in_no_text(node) => None,
            Tm::Head(_) => word(ast.span(node)).map(str::to_string),
            // (an opened field: the text has its name)
            Tm::Proj(..) if ast.is_an_opened_field(node) => {
                word(ast.span(node)).map(str::to_string)
            }
            Tm::OpApp { parts, args, .. } => {
                let words = (parts.iter().map(|p| word(*p))).collect::<Option<Vec<_>>>()?;
                // (a section is one word, `⊗◌`, which holds its parts and its open places: it is cut into its parts)
                let written: Vec<&str> = (words.iter())
                    .flat_map(|word| antt_text::atoms::atoms(word))
                    .collect();
                // parts and places alternate. With as many of the one as of the other, an operand that is written says which comes first
                let (p, h) = (written.len(), args.len());
                let place_first = match (
                    args.first().copied().flatten(),
                    args.last().copied().flatten(),
                ) {
                    _ if h == p + 1 => true,
                    _ if h + 1 == p => false,
                    _ if h != p => return None,
                    // (or a section's word, if it begins with an open place)
                    _ if words.first()?.starts_with(antt_text::atoms::HOLE) => true,
                    (Some(a), _) => ast.span(a).start < parts.first()?.start,
                    (None, Some(b)) => ast.span(b).start < parts.last()?.start,
                    _ => return None,
                };
                // (the module before the first part stands before the whole name)
                let (module, first) = written.first()?.rsplit_once('.').unzip();
                let mut name = module.map_or(String::new(), |it| format!("{it}."));
                let rest = written.iter().skip(usize::from(first.is_some())).copied();
                let mut written = first.into_iter().chain(rest);
                for k in 0..p + h {
                    name.push_str(match (k % 2 == 0) == place_first {
                        true => "◌",
                        false => written.next().expect("counted"),
                    });
                }
                Some(name)
            }
            _ => None,
        }
    }

    /// The data types that declare the candidates of a constructor's name, as a datum of a message; none, if none of them is admitted. So that a reader who meant a definition
    /// of the same spelling, not in scope, sees what the name in scope is.
    fn owners_of(
        &self,
        cx: &Cx,
        candidates: &[crate::ast::GlobalId],
    ) -> constructor_of_wrong_type::Owners {
        let mut owners: Vec<String> = candidates
            .iter()
            .filter_map(|c| match self.seen.row(*c).kernel {
                KernelRef::Con(cr) => self.data_read(cr.data).map(|d| {
                    d.sorts[d.cons[cr.con as usize].sort as usize]
                        .name
                        .to_string()
                }),
                _ => None,
            })
            .collect();
        // (by name, not in the order of the imports that brought the candidates in)
        owners.sort();
        owners.dedup();
        constructor_of_wrong_type::Owners(owners.iter().map(|o| self.named_in(cx, o)).collect())
    }

    /// The refusal of a constructor's name, at `head_span`, none of whose `candidates` builds `expected`.
    #[cold]
    #[inline(never)]
    pub(super) fn of_another_data_type(
        &mut self,
        (outer_cx, cx): (&Cx, &Cx),
        st: &mut Reader<'_, '_>,
        (expected, sort): (&Val, SortRef),
        whole: Option<(&Cx, &Val)>,
        candidates: &[crate::ast::GlobalId],
        (name_at, head_span): (TmRef, Span),
    ) -> ElabError {
        let name = self.constructor_as_written(candidates, name_at);
        let (shown, shown_metas) = match whole {
            Some((outer, whole)) => self.show_val_metas(outer, st, whole),
            None => self.show_val_metas(cx, st, expected),
        };
        // two data types of ONE spelling (the prelude's `Dec` beside an imported `Dec` whose
        // constructors were not imported): name whose constructor the `yes` in scope is, or
        // the message reads "`yes` is not a constructor of Dec"
        let expected_name: Option<String> = self
            .data_read(sort.data)
            .map(|d| d.sorts[sort.sort as usize].name.to_string());
        let owners: Vec<String> = candidates
            .iter()
            .filter_map(|c| match self.seen.row(*c).kernel {
                KernelRef::Con(cr) => self.data_read(cr.data).map(|d| {
                    d.sorts[d.cons[cr.con as usize].sort as usize]
                        .name
                        .to_string()
                }),
                _ => None,
            })
            .collect::<std::collections::BTreeSet<_>>()
            .into_iter()
            .collect();
        let refl_at_a_path = self.refl_at_a_path(st, candidates, whole);
        let bare = |n: &str| n.rsplit('.').next().unwrap_or(n).to_string();
        let same_spelling = expected_name
            .as_deref()
            .is_some_and(|e| owners.iter().any(|o| o != e && bare(o) == bare(e)));
        // (the expected type, if it has a constructor of that name too)
        let its_own = (self.data_read(sort.data))
            .is_some_and(|d| {
                (d.cons.iter()).any(|c| c.sort == sort.sort && bare(&c.name) == bare(&name))
            })
            .then(|| self.said_in(outer_cx, expected_name.as_deref().unwrap_or_default()))
            .filter(|data| !same_spelling && !data.is_a_mark());
        let refusal = (self.whose(&shown_metas).finds(head_span, |reason| {
            constructor_of_wrong_type::Finding::OfAnotherDataType {
                constructor: Box::new(self.named_so(&name, None)),
                of: self.owners_of(cx, candidates),
                of_the_same_spelling: same_spelling,
                expected: ShownTerm::of(&shown),
                // (beneath peeled binders: the data type is the one that the expected type ends in, named when it is known)
                ends_in: whole.map(|_| {
                    let data_type =
                        (expected_name.as_deref()).map(|data| self.named_in(outer_cx, data));
                    Box::new(constructor_of_wrong_type::EndsIn {
                        data_type,
                        refl_at_a_path,
                    })
                }),
                reason,
            }
        }))
        .with_sides(Some(shown), None);
        match its_own {
            Some(data) => refusal.advise(format!(
                "write `{data}.{}` for the one that `{data}` has",
                crate::names::shown(&bare(&name))
            )),
            None => refusal,
        }
    }

    /// [`Self::at_another_index`] of the two types alone.
    pub(super) fn index_of_a_constructor(
        &mut self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        constructor: crate::matter::NamedItem,
        [target, expected]: [Val; 2],
        e: &super::unify::UnifyError,
        span: Span,
    ) -> ElabError {
        // (an expected type that was open at the constructor may have come to be another type)
        let (sort, app, its) = match (view(st, expected), view(st, target)) {
            (
                View::Data { sort, app },
                View::Data {
                    sort: built,
                    app: its,
                },
            ) if sort == built => (sort, app, its),
            _ => return self.mismatch(cx, st, &target, &expected, e, span),
        };
        let nparams = self.data_read(sort.data).expect("admitted").nparams();
        let former = self.mk(span, K::DataTy(sort, app.levels));
        let former = cx.k.eval(st, former);
        let former = st.m.apps(former, app.args[..nparams].iter().copied());
        let (of, types) = ((app, former, &its.args[nparams..]), (target, &expected));
        self.at_another_index(cx, st, &|_| constructor.clone(), of, types, e, span)
    }

    /// The refusal of a constructor whose `target`, at the indices `mine`, is not `expected`.
    #[cold]
    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn at_another_index(
        &mut self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        constructor: &dyn Fn(&Self) -> crate::matter::NamedItem,
        (app, at_the_parameters, mine): (App, Val, &[Val]),
        (target, expected): (Val, &Val),
        e: &super::unify::UnifyError,
        span: Span,
    ) -> ElabError {
        let nparams = app.args.len() - mine.len();
        // The message names the first index that differs from the expected type's as the two stand, else the first that is not known
        // to be equal, else it compares the two whole types. It looks no further than an index that is not known to be equal and
        // that a later index's type mentions.
        let (formation, all) = st.m.function(app.whole);
        let mut fty = st.m.along(formation, all.to(nparams), false);
        let (mut differs, mut open, mut types) = (None, None, Vec::new());
        for (k, &m) in mine.iter().enumerate() {
            let View::Pi { dom, cod, .. } = view(st, fty) else {
                break;
            };
            types.push(dom);
            let theirs = app.args[nparams + k];
            let stands = super::unify::as_they_stand(cx, st, Some(dom), m, theirs);
            match stands {
                super::unify::AsTheyStand::Equal => {}
                super::unify::AsTheyStand::Differ => {
                    differs = Some(k);
                    break;
                }
                super::unify::AsTheyStand::Open => {
                    open = open.or(Some(k));
                    if st.names_its_variable(cod) {
                        break;
                    }
                }
            }
            fty = st.inst(cod, theirs);
        }
        let Some(k) = differs.or(open) else {
            return self.mismatch(cx, st, &target, expected, e, span);
        };
        let (mine, theirs) = (mine[k], app.args[nparams + k]);
        let constructor = constructor(self);
        let [(m, mut in_text_order), (t, theirs_metas)] =
            self.show_two_vals_metas_capped(cx, st, None, &mine, &theirs);
        let (x, expected_metas) = self.show_val_metas(cx, st, expected);
        in_text_order.extend(expected_metas);
        // (the expected type as the data type that it is, where it is written otherwise: `Inv n 0` is `Le 1 n`)
        let as_data =
            st.m.apps(at_the_parameters, app.args[nparams..].iter().copied());
        let (as_data, as_data_metas) = self.show_val_metas(cx, st, &as_data);
        // (not one that was not written out, nor a long one: the two indices are quoted short, and this would print them whole)
        let text = as_data.print();
        let says_nothing = text == x.print()
            || text.len() > crate::report::UNLIKE_CAP
            || text.starts_with(super::NOT_SHOWN);
        if !says_nothing {
            in_text_order.extend(as_data_metas);
        }
        in_text_order.extend(theirs_metas);
        let why = self.because_and_whose(e, &in_text_order);
        let texts = (m.print(), t.print());
        use crate::matter::{Compared, SideIs};
        let are = [SideIs::OfTheConstructor, SideIs::OfTheExpectedType];
        let sides = [(are[0].words(), &*texts.0), (are[1].words(), &*texts.1)];
        let printed = &in_text_order.printed;
        let indices = Compared::Indices.words();
        self.compute_sides_later(cx, st, span, indices, sides, printed, [mine, theirs]);
        self.the_sides_are(Compared::Indices, are);
        if differs.is_none() {
            self.the_sides_were_not_found_to_differ();
        }
        // (the index that the message speaks of, at its own type: the loop above went no further than an index that a later one's type mentions)
        let compared = (Some(types[k]), [mine, theirs]);
        self.noting_what_has_holes(cx, st, &in_text_order, compared, why, |why| {
            why.finds(span, |reason| type_mismatch::Finding::IndexOfAConstructor {
                constructor: Box::new(constructor.clone()),
                lands_at: ShownTerm::of(&m),
                position: k + 1,
                expected: ShownTerm::of(&x),
                as_data: (!says_nothing).then(|| ShownTerm::of(&as_data)),
                wanted: ShownTerm::of(&t),
                reason,
            })
            .beginning_with_where_they_differ(
                Compared::Indices,
                [
