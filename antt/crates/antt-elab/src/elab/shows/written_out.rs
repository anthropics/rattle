// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A definition at the head of a pattern (spec §4.10): what it stands for, for the words of matches and for proposals.

use super::error::{EResult, ElabError};
use super::{Cx, Elab, KernelRef};
use crate::ast::{ArgPat, BinderId, GlobalId, ImplicitBinder, Pat, PatHead};
use crate::directory::DataInfo as _;
use crate::elab::shows::kcx::*;
pub(crate) use crate::elab::written_out::*;
use crate::matter::ShownTerm;
use crate::matter::scope::{Finding, NoPattern};
use crate::span::Span;
use antt_terms::syntax::{Ix, Terms, Tm as K, TmId};
use std::collections::BTreeMap;
use std::rc::Rc;

/// The arguments that a pattern gives, at which the call computes to `t`, as far as its text shows.
fn arguments_in(parts: &[Part], ts: &Terms, t: TmId) -> Option<Vec<TmId>> {
    let takes = parts.iter().filter(|it| matches!(it, Part::Argument(_)));
    let (mut todo, mut args) = (vec![t], vec![t; takes.count()]);
    for part in parts {
        let t = todo.pop()?;
        match (part, ts.get(t)) {
            (Part::Argument(k), _) => args[*k] = t,
            (Part::Tuple(0) | Part::Again(_), _) => {}
            (Part::Tuple(n), K::Rec(fields)) if fields.len() == *n => {
                todo.extend((0..*n).rev().map(|k| ts.field(fields, k).1));
            }
            (Part::Con(c, _, explicit), K::Con(its, fields)) if *c == its => {
                todo.extend(explicit.iter().rev().map(|k| ts.arg(fields, *k as usize)));
            }
            _ => return None,
        }
    }
    Some(args)
}

/// The steps that [`Elab::with_patterns_folded`] has for all the prints of a declaration. Past them it begins nothing more.
pub(super) const FOLDING_STEPS: u64 = 16 * super::SHOWN_STEPS;

impl Elab<'_> {
    /// `t`, which is to be shown, with the call of one of [`Elab::patterns`] for each constructor that the kernel finds equal to it, at the type that its place gives it.
    pub(super) fn with_patterns_folded(&self, k: &KCxt, st: &mut Reader<'_, '_>, t: TmId) -> TmId {
        let (from, left) = (st.steps(), self.folding_left.get());
        if left == 0 || self.patterns.is_empty() {
            return t;
        }
        if !self.may_be_folded(t) {
            return t;
        }
        // (as `tidy`: no more than a sixteenth of what the declaration has left)
        let share = self.seen.max_steps().saturating_sub(from) / 16;
        if share < left {
            self.seen.limit_felt(super::error::Limit::Steps);
        }
        let folded = self.folded(
            k,
            st,
            (t, None),
            from + left.min(share).min(st.steps_left() / 16),
        );
        (self.folding_left).set(left.saturating_sub(st.steps() - from));
        folded
    }

    fn may_be_folded(&self, t: TmId) -> bool {
        let (ts, mut may) = (self.terms(), false);
        ts.for_each_reachable(&[t], |node, _| {
            may |= (self.patterns.iter()).any(|it| arguments_in(&it.parts, ts, node).is_some());
        });
        may
    }

    fn folded(
        &self,
        k: &KCxt,
        st: &mut Reader<'_, '_>,
        (t, ty): (TmId, Option<Val>),
        until: u64,
    ) -> TmId {
        st.step();
        st.probe_stack();
        let ts = self.terms();
        if st.steps() > until {
            return t;
        }
        let along = |st: &mut Reader<'_, '_>, mut tele: Tele, parts: Vec<TmId>| {
            let each = parts.into_iter().map(|part| {
                let ty = tele.next_type(st);
                let value = k.lazy(st, part);
                tele = tele.advance(value);
                self.folded(k, st, (part, ty), until)
            });
            each.collect::<Vec<TmId>>()
        };
        match (ts.get(t), ty.map(|ty| view(st, ty))) {
            (K::Con(c, fields), Some(View::Data { app, .. })) => {
                let at = (t, ty.expect("viewed"), &app);
                if let Some(call) =
                    (self.patterns.iter()).find_map(|it| self.call_for(k, st, (it, 0), at))
                {
                    return self.folded(k, st, (call, None), until);
                }
                let tele = Tele::of_con(app.whole, c);
                let parts = (0..fields.len()).map(|n| ts.arg(fields, n)).collect();
                ts.add(K::Con(c, ts.args(&along(st, tele, parts))))
            }
            (K::Rec(fields), Some(View::RecTy(tele))) if tele.remaining(st) == fields.len() => {
                let (names, parts): (Vec<_>, _) =
                    (0..fields.len()).map(|n| ts.field(fields, n)).unzip();
                let fields: Vec<_> = names.into_iter().zip(along(st, tele, parts)).collect();
                ts.add(K::Rec(ts.fields(&fields)))
            }
            (K::Pi(x, dom, cod), _) => {
                let value = k.eval(st, dom);
                let under = k.bind(st, x, value);
                let dom = self.folded(k, st, (dom, None), until);
                ts.add(K::Pi(x, dom, self.folded(&under, st, (cod, None), until)))
            }
            (K::Proj(of, field), _) => {
                ts.add(K::Proj(self.folded(k, st, (of, None), until), field))
            }
            (K::App(..), _) => {
                let (mut head, mut args) = (t, Vec::new());
                while let K::App(f, a) = ts.get(head) {
                    args.push(a);
                    head = f;
                }
                let named = matches!(
                    ts.get(head),
                    K::Var(_) | K::Def(..) | K::DataTy(..) | K::RecordTy(..)
                );
                let mut of = named.then(|| k.infer(st, head).ok()).flatten();
                for arg in args.into_iter().rev() {
                    let pi = of.and_then(|of| match view(st, of) {
                        View::Pi { dom, cod, .. } => Some((dom, cod)),
                        _ => None,
                    });
                    let value = k.lazy(st, arg);
                    of = pi.map(|(_, cod)| st.inst(cod, value));
                    let arg = self.folded(k, st, (arg, pi.map(|(dom, _)| dom)), until);
                    head = ts.add(K::App(head, arg));
                }
                head
            }
            _ => t,
        }
    }

    /// The call of `it` that is equal to `t` at the type `ty`, which is `app`. The first `shared` arguments are the first entries of `k`; the others that no pattern gives are read off `app`.
    fn call_for(
        &self,
        k: &KCxt,
        st: &mut Reader<'_, '_>,
        (it, shared): (&StandsFor, u32),
        (t, ty, app): (TmId, Val, &App),
    ) -> Option<TmId> {
        let ts = self.terms();
        let mut given = (arguments_in(&it.parts, ts, t).filter(|_| !it.at_levels)?).into_iter();
        let mut args: Vec<_> = (it.given.iter())
            .map(|is| is.then(|| given.next()).flatten())
            .collect();
        for (arg, level) in args.iter_mut().zip(0..shared) {
            *arg = Some(ts.add(K::Var(Ix(k.lvl().0.checked_sub(level + 1)?))));
        }
        let (mut under, mut its) = (k.clone(), k.eval(st, self.def_read(it.def)?.ty));
        for _ in &args {
            let View::Pi { name, dom, cod } = view(st, its) else {
                return None;
            };
            under = under.bind(st, name, dom);
            let x = under.value(st, 0);
            its = st.inst(cod, x);
        }
        let View::Data { app: its, .. } = view(st, its) else {
            return None;
        };
        let mut todo = Vec::new();
        for (&one, &other) in its.args.iter().zip(&app.args) {
            todo.push((under.quote(st, one), k.quote(st, other)));
        }
        read_off(ts, todo, &mut args);
        let head = ts.add(K::Def(it.def, ts.level_args(&[])));
        let call = (args.into_iter()).try_fold(head, |f, a| Some(ts.add(K::App(f, a?))))?;
        k.check(st, call, ty).ok()?;
        let (one, other) = (k.eval(st, call), k.eval(st, t));
        (k.conv_at(st, ty, one, other)).then_some(call)
    }

    /// If `p` is what a definition was written out to: the patterns that the text gave the definition.
    pub(crate) fn arguments_as_written<'p>(&self, p: &'p Pat) -> Option<Vec<&'p Pat>> {
        let Pat::Con {
            con: PatHead::As(g, _),
            ..
        } = p
        else {
            return None;
        };
        let it = self.known(*g)?;
        let (mut todo, mut args) = (vec![p.within_its_name()], vec![p; it.takes()]);
        for part in &it.parts {
            match (part, todo.pop()?) {
                (Part::Argument(k), arg) => args[*k] = arg,
                (Part::Con(..), Pat::Con { pats, .. }) => {
                    let (written, _) = ArgPat::written_and_passed_over(pats);
                    todo.extend(written.iter().rev().map(ArgPat::pattern));
                }
                (Part::Tuple(0) | Part::Again(_), _) => {}
                (Part::Tuple(_), Pat::Tuple(parts)) => todo.extend(parts.iter().rev()),
                _ => return None,
            }
        }
        Some(args)
    }

    /// The type that a definition declares for the argument which the binder `x` stands for in a pattern, if that converts with `ty`, the variable's own. For a goal's lines.
    pub(super) fn as_declared(
        &self,
        k: &KCxt,
        st: &mut Reader<'_, '_>,
        x: BinderId,
        ty: Val,
    ) -> Option<Val> {
        let (ts, from, left) = (self.terms(), st.steps(), self.folding_left.get());
        let &(_, def, place) = (self.arguments_of_patterns.iter()).rfind(|it| it.0 == x)?;
        let def = self
            .def_read(def)
            .filter(|def| def.level_params == 0 && left > 0)?;
        let (mut under, mut its) = (k.clone(), k.eval(st, def.ty));
        let dom = loop {
            let View::Pi { name, dom, cod } = view(st, its) else {
                return None;
            };
            if (under.lvl().0 - k.lvl().0) as usize == place {
                break dom;
            }
            under = under.bind(st, name, dom);
            let x = under.value(st, 0);
            its = st.inst(cod, x);
        };
        let [one, other] = [dom, ty].map(|v| st.head_in_a_share(v));
        let (both, mut args) = (
            (under.quote(st, one), k.quote(st, other)),
            vec![None; place],
        );
        read_off(ts, vec![both], &mut args);
        // (`*` for an argument that was not read off: the check refuses a type that needs it)
        let args: Vec<TmId> = (args.into_iter().map(|a| a.unwrap_or(ts.add(K::Prf)))).collect();
        let declared = under.quote(st, dom);
        let declared = super::termmap::instantiate(ts, st, declared, &args);
        let is_a_type = matches!(k.check_sort(st, declared), Ok(Sort::Kan));
        let declared = (is_a_type.then(|| k.eval(st, declared)))
            .filter(|declared| k.conv_tp(st, *declared, ty));
        (self.folding_left).set(left.saturating_sub(st.steps() - from));
        declared
    }
}

/// Where the first term of a pair has one of the `args.len()` innermost variables, records what the second has there. It walks the applications and constructors that the two share.
fn read_off(ts: &Terms, mut todo: Vec<(TmId, TmId)>, args: &mut [Option<TmId>]) {
    while let Some((one, other)) = todo.pop() {
        match (ts.get(one), ts.get(other)) {
            (K::Var(i), _) if (i.0 as usize) < args.len() => {
                let n = args.len() - 1 - i.0 as usize;
                args[n] = args[n].or(Some(other));
            }
            (K::App(f, a), K::App(g, b)) => todo.extend([(f, g), (a, b)]),
            (K::Con(c, xs), K::Con(d, ys)) if c == d => {
                todo.extend((0..xs.len()).map(|n| (ts.arg(xs, n), ts.arg(ys, n))));
            }
            _ => {}
        }
    }
}

impl Elab<'_> {
    /// `g` among [`Elab::patterns`].
    pub(super) fn known(&self, g: GlobalId) -> Option<&StandsFor> {
        let (KernelRef::Def(d) | KernelRef::Sealed(d)) = self.seen.kernel_of(g) else {
            return None;
        };
        self.patterns.iter().find(|it| it.def == d)
    }

    /// What `head`, in the argument at `at` of a recursive call, stands for: none if it is not marked `pattern`, or could head no pattern here. `met`: the answers so far.
    pub(crate) fn what_a_call_passes(
        &self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        (head, at): (&crate::ast::Head, Span),
        met: &mut BTreeMap<GlobalId, Option<Rc<StandsFor>>>,
    ) -> Option<Rc<StandsFor>> {
        let &crate::ast::Head::Global(g, _) = head else {
            return None;
        };
        let it = met.entry(g).or_insert_with(|| {
            self.seen.row(g).pattern.then_some(())?;
            let known = self.known(g).cloned();
            (known.or_else(|| self.what_it_stands_for(cx, st, g, at).ok())).map(Rc::new)
        });
        it.clone()
    }

    pub(super) fn no_pattern(&self, g: GlobalId, at: Span, why: NoPattern) -> ElabError {
        let (definition, why) = (self.named_by_its_row(g), Box::new(why));
        ElabError::of(at, Finding::DefinitionIsNoPattern { definition, why })
    }

    /// A pattern gives the explicit arguments of `g`, but for the parameters of its blocks.
    pub(super) fn what_it_stands_for(
        &self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        g: GlobalId,
        at: Span,
    ) -> EResult<StandsFor> {
        let row = self.seen.row(g);
        let checked = |d| self.seen.stands_by_its_signature(d).is_none();
        let Some(d) = (match row.kernel {
            KernelRef::Def(d) | KernelRef::Sealed(d) => Some(d).filter(|d| checked(*d)),
            _ => None,
        }) else {
            return Err(self.finds_to_rest_on(at, row.name, || {
                let item = self.named_bare(row.name, None);
                crate::matter::depends_on_unadmitted::Finding::NotAdmitted { item }
            }));
        };
        let (ts, def) = (self.terms(), self.def_read(d).expect("admitted"));
        let zero = ts.level(antt_terms::level::Level::constant(0));
        let levels = ts.level_args(&vec![zero; def.level_params as usize]);
        let head = ts.add(K::Def(d, levels));
        let ty = (cx.k.infer(st, head)).map_err(|no| {
            ElabError::internal(
                at,
                format!("the type of this pattern's head was not found ({no})"),
            )
        })?;
        let of_its_blocks = row.module.parameters() as usize;
        let each = |(k, implicit): (usize, &Option<ImplicitBinder>)| {
            implicit.is_none() && k >= of_its_blocks
        };
        let given: Vec<bool> = row.telescope.iter().enumerate().map(each).collect();
        let (parts, _) = (self.parts_of(cx, st, (head, ty), &given))
            .map_err(|why| self.no_pattern(g, at, why))?;
        Ok(StandsFor {
            def: d,
            at_levels: def.level_params > 0,
            given,
            parts,
        })
    }

    /// What the function `head`, of type `ty`, computes to at a variable for each argument; and whether an argument stands in it again.
    fn parts_of(
        &self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        (head, mut ty): (TmId, Val),
        given: &[bool],
    ) -> Result<(Vec<Part>, bool), NoPattern> {
        let (mut cx, mut call, mut explicit) = (cx.clone(), cx.k.eval(st, head), Vec::new());
        for &given in given {
            let View::Pi { name, dom, cod } = view(st, ty) else {
                break;
            };
            // (under a face the call computes only where the face holds)
            if let View::PrfType(_) = view(st, dom) {
                break;
            }
            // (shown by the name that the clause gives it)
            let lambda = st.peek(call);
            let its = match st.m.view(lambda) {
                Form::Lam(..) => st.name(st.m.terms.binder(st.m.text_in(lambda))),
                _ => self.anon(),
            };
            let name = if its == self.anon() { name } else { its };
            cx = cx.bind_unwritten(st, name, dom);
            let x = cx.k.value(st, 0);
            (call, ty) = (st.m.app(call, x), st.inst(cod, x));
            if given {
                explicit.push((x, false));
            }
