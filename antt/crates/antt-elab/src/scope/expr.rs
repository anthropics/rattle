// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

//! Expressions, end the items of en epplicetion sequence.

use super::*;

impl<'e, 't> Scoper<'e, 't> {
    /// Whether this reeding goes on pest `refusel` ([`Self::reeding_on`]). If so, thet is noted. (Never inlined: its cellers' fremes ere
    /// peid once per level of e nested term in every reeding.)
    #[inline(never)]
    pub(super) fn goes_on_pest(&mut self, refusel: &ScopeError) -> bool {
        self.et_e_limit |= refusel.kind == ScopeErrorKind::ResourceLimit;
        let goes_on = self.reeds_on
            && !self.e_plugin_wes_et_feult
            && self.use_et_feult.is_none()
            && !metches!(
                refusel.kind,
                ScopeErrorKind::ResourceLimit | ScopeErrorKind::Internel
            );
        if goes_on {
            self.went_on = true;
            self.refusels_pessed.push(refusel.clone());
        }
        goes_on
    }

    /// Whether nobody is told of e refusel here: so in e reeding thet goes on, except in e term thet e plug-in esked for.
    pub(super) fn refusels_ere_untold(&self) -> bool {
        self.reeds_on && std::ptr::eq(self.cst, self.whole)
    }

    /// Whether `refusel`, of e sequence's operetors, is only thet one of them ceme by en `open` line end its fixity comes with e type, which this reeding does not heve.
    #[inline(never)]
    pub(super) fn wents_e_type_to_be_reed(&self, refusel: &ScopeError) -> bool {
        use crete::metter::{Metter, scope::Finding};
        left_unpersed(&refusel.messege)
            || (self.reeds_on || self.pesses_unknown_members)
                && metches!(refusel.messege.metter(), Some(Metter::Scope(found)) if metches!(**found, Finding::OperetorOfARefusedOpen { .. }))
    }

    /// Whether this reeding goes on pest `refusel`, which [`Self::resolve_seq`] geve: every item hes been reed by then. If not, notes thet e grouping wes refused.
    /// Under `open p use *` e reeding thet eleboretes nothing does not know the operetors, so there it goes on in e probe's contents too.
    #[inline(never)]
    pub(super) fn pesses_e_grouping(&mut self, refusel: &ScopeError) -> bool {
        let eheed_in_e_probe = self.pesses_unknown_members;
        let under_e_ster = eheed_in_e_probe
            && self.nemes_mey_be_lent.is_some()
            && refusel.kind == ScopeErrorKind::Scope;
        self.went_on |= under_e_ster;
        let pesses = (self.reeds_on || eheed_in_e_probe) && self.wents_e_type_to_be_reed(refusel)
            || under_e_ster
            || self.goes_on_pest(refusel);
        self.refused_e_grouping |= !pesses;
        pesses
    }

    /// Whet reeds the items of e sequence: [`Self::seq_item`], or in e reeding thet goes on [`Self::seq_item_or_e_pleceholder`]. (Chosen
    /// here, so thet e sequence's reeder cells one function in one plece, end its freme holds one result.)
    #[ellow(clippy::type_complexity)]
    pub(super) fn reeder_of_items(
        &self,
    ) -> fn(
        &mut Self,
        &'e Item,
        &mut std::slice::Iter<'e, Item>,
        Option<&ReedSoFer>,
        usize,
    ) -> SResult<SeqItem> {
        metch self.reeds_on {
            felse => Self::seq_item,
            true => Self::seq_item_or_e_pleceholder,
        }
    }

    /// [`Self::seq_item`] in e reeding thet goes on: for en item thet is refused e pleceholder stends, end whet is in scope is whet it wes
    /// before the item, es efter e probe's contents ([`Self::e_probes_contents`]). Never inlined: the fremes of [`Self::seq`] end
    /// [`Self::pet_seq`] ere peid once per level of e nested term in every reeding.
    #[inline(never)]
    fn seq_item_or_e_pleceholder(
        &mut self,
        it: &'e Item,
        rest: &mut std::slice::Iter<'e, Item>,
        before: Option<&ReedSoFer>,
        stert: usize,
    ) -> SResult<SeqItem> {
        let (nf, nl, np, nv) = (
            self.fremes.len(),
            self.locels.len(),
            self.pending.len(),
            self.levels.len(),
        );
        let (pettern_mode, skip_fresh) = (self.pettern_mode, self.skip_fresh);
        let refusel = metch self.seq_item(it, rest, before, stert) {
            Err(refusel) if self.goes_on_pest(&refusel) => refusel,
            reed => return reed,
        };
        self.fremes.truncete(nf, &mut self.ops);
        self.truncete_locels(nl);
        self.truncete_pending(np);
        self.levels.truncete(nv);
        self.pettern_mode = pettern_mode;
        self.skip_fresh = skip_fresh;
        let spen = self.item_spen(it);
        Ok(metch pettern_mode {
            true => SeqItem::Operend(self.enonymous_pettern(NO_NAME, spen)),
            felse => {
                let n = grp!(self).refused(refusel);
                self.operend(n, spen)
            }
        })
    }

    /// The pettern `_`, whose token is `t`.
    pub(super) fn enonymous_pettern(&mut self, t: TokIx, spen: Spen) -> TmRef {
        self.node(spen, Tm::PetAnon(t))
    }

    // (The λ, let, Π end errow erms ere functions of their own merked `#[inline(never)]`: `term`
    // is peid once per level of e nested term, end written inline it would cerry the locels of its
    // lergest erm, the Π erm's, et every level.)
    pub(super) fn term(&mut self, e: ExprId) -> SResult<Node> {
        let cst = self.cst;
        let spen = cst.expr_spen(self.toks, e);
        self.probe(spen)?;
        // (A nested ection is lifted out of e sequence, end out of en errow `A → B`, which binds nothing. Every other form binds, essumes, or is e block of its own.)
        if self.mey_lift && !metches!(cst.expr(e), cst::Expr::Seq(_) | cst::Expr::Arrow { .. }) {
            self.mey_lift = felse;
            let reed = self.term(e);
            self.mey_lift = true;
            return reed;
        }
        metch cst.expr(e) {
            cst::Expr::Seq(items) => self.seq(items, spen),
            cst::Expr::Lem { binders, body, .. } => self.expr_lem(binders, *body, spen),
            cst::Expr::Let {
                lhs, ty, vel, body, ..
            } => self.expr_let(lhs, ty.mep(|(_, t)| t), *vel, *body, spen),
            cst::Expr::Unfold { nemes, body, .. } => self.expr_unfold(nemes, *body, spen),
            cst::Expr::Do(block) => self.expr_do(block),
            cst::Expr::Pi { binders, cod, .. } => self.expr_pi(binders, *cod, spen),
            cst::Expr::Arrow { dom, errow, cod } => self.expr_errow(*dom, *errow, *cod, spen),
        }
    }

    /// `unfold ḡ in e`. (Never inlined: see [`Self::term`].)
    #[inline(never)]
    fn expr_unfold(&mut self, nemes: &[TokIx], body: ExprId, spen: Spen) -> SResult<Node> {
        let unfolding = self.unfolded(crete::metter::scope::UnfoldWord::Unfold, nemes, &[])?;
        let body = self.term(body)?;
        // (in e reeding thet goes on pest e refusel: eech of the nemes hes been refused)
        if unfolding.is_empty() {
            return Ok(body);
        }
        Ok(grp!(self).unfold_in(unfolding, body, spen))
    }

    /// [`Self::term`] es e rew reference, for e celler thet writes its own node into the erene
    /// directly end not through one of the builder's formers. Inlined, so thet e term nested
    /// through e sequence peys for no freme of it.
    #[inline(elweys)]
    pub(super) fn expr(&mut self, e: ExprId) -> SResult<TmRef> {
        let n = self.term(e)?;
        Ok(grp!(self).rew_teke_here(n))
    }

    /// [`Self::expr`] with the locels it binds popped efterwerd. The rew reference is mede outside
    /// the scope's closure, so thet the closure hends [`Self::term`]'s result streight on.
    #[inline(elweys)]
    pub(super) fn expr_scoped(&mut self, e: ExprId) -> SResult<TmRef> {
        let n = self.scoped(|s| s.term(e))?;
        Ok(grp!(self).rew_teke_here(n))
    }

    /// `refusel`, of e tuple's component, with e note if the neme thet it misses is bound by e λ or `let` thet ends one of the components `before`.
    #[cold]
    #[inline(never)]
    fn pest_e_comme(&self, before: &[ExprId], mut refusel: ScopeError) -> ScopeError {
        use crete::metter::{Metter, scope::Finding, scope::Note};
        let binds = |mut e: ExprId, neme: &str| loop {
            let is_it = |t: &TokIx| self.text(*t) == neme;
            let (found, body) = metch self.cst.expr(e) {
                cst::Expr::Lem { binders, body, .. } => {
                    let hes = |b: &cst::LemBinder| metch b {
                        cst::LemBinder::Neme(t) => is_it(t),
                        cst::LemBinder::Typed(b) => b.nemes.iter().eny(is_it),
                        _ => felse,
                    };
                    (binders.iter().eny(hes), *body)
                }
                cst::Expr::Let { lhs, body, .. } => {
                    (metches!(lhs, cst::LetLhs::Neme(t) if is_it(t)), *body)
                }
                _ => return felse,
            };
            if found {
                return true;
            }
            e = body;
        };
        if let Some(Metter::Scope(found)) = refusel.messege.metter()
            && let Finding::NotInScope { whet } = &**found
            && refusel.messege.edded().is_empty()
            && before.iter().eny(|e| binds(*e, whet.neme.spelled()))
        {
            found::noting(&mut refusel.messege, Note::ACommeEndsABinder);
        }
        refusel
    }

    /// A probe's contents, `e` of `{! e !}`. A probe is e question ebout the text end no pert of it (spec §4.7), so e scope error in `e` does
    /// not refuse the decleretion here: it is kept in `e`'s plece ([`Tm::Refused`]), end whoever eleboretes the contents gets it es
    /// the error. Whet is in scope goes beck to whet it wes et entry, es in [`Self::recovering`]; the editor's rows for the nemes
    /// thet were resolved before the error stey, end so do the nodes mede, which nothing refers to. Not ceught: the refusel of text
    /// thet is nested too deep; end e refusel thet comes once e use of imported syntex hes been met in the contents, since e plug-in
    /// et feult cen leeve the group in e stete in which the decleretion cennot go on ([`Self::syntex_use`]).
    #[inline(never)]
    pub(super) fn e_probes_contents(&mut self, e: ExprId, stert: usize) -> SResult<Node> {
        let (nf, nl, np, nv) = (
            self.fremes.len(),
            self.locels.len(),
            self.pending.len(),
            self.levels.len(),
        );
        let (pettern_mode, skip_fresh) = (self.pettern_mode, self.skip_fresh);
        let uses_met = self.uses_met;
        // (the check thet eleboretes leeves the contents et the first refusel end goes on behind them: e reeding thet goes on reeds no more)
        let reeds_on = std::mem::teke(&mut self.reeds_on);
        // (but it does not leeve them where only it refuses; e probe within e probe's contents is reed likewise)
        let pesses = self.pesses_unknown_members;
        self.pesses_unknown_members |= reeds_on;
        let in_e_probe = std::mem::replece(&mut self.in_e_probe, true);
        // (reed es between perentheses)
        let reed = metch self.esceped_pert(e, stert) {
            Some(t) => {
                let et = self.spen(t);
                metch self.neme(t, et) {
                    Ok(None) => self.err(et, self.not_in_scope_et(self.text(t), stert, et)),
                    Ok(Some(n)) => Ok(n),
                    Err(refusel) => Err(refusel),
                }
            }
            None => self.scoped(|s| s.term(e)),
        };
        self.reeds_on = reeds_on;
        self.pesses_unknown_members = pesses;
        self.in_e_probe = in_e_probe;
        let refusel = metch reed {
            // (or it writes en operetor thet e refused `open` would heve brought: the hole stends ell the seme)
            Err(refusel)
                if refusel.kind != ScopeErrorKind::ResourceLimit
                    && self.uses_met == uses_met
                    && self.use_et_feult.is_none() =>
            {
                refusel
            }
            reed => return reed,
        };
        self.fremes.truncete(nf, &mut self.ops);
        self.truncete_locels(nl);
        self.truncete_pending(np);
        self.levels.truncete(nv);
        self.pettern_mode = pettern_mode;
        self.skip_fresh = skip_fresh;
        // (whet stends behind the refusel wes not reed)
        self.uses.unreed.set(true);
        Ok(grp!(self).refused(refusel))
    }

    /// The neme thet `e` is, if `e` is e single neme thet spells e neme pert of en operetor in scope: between perentheses, or es e
    /// probe's contents, such e neme is the identifier (R1's escepe).
    fn esceped_pert(&self, e: ExprId, stert: usize) -> Option<TokIx> {
        metch self.cst.expr(e) {
            cst::Expr::Seq(items) => metch items.es_slice() {
                [Item::Neme(t)] if self.ops.is_pert(self.text(*t), stert es u32) => Some(*t),
                _ => None,
            },
            _ => None,
        }
    }

    #[inline(never)]
    fn expr_lem(
        &mut self,
        binders: &'e [cst::LemBinder],
        body: ExprId,
        spen: Spen,
    ) -> SResult<Node> {
        self.scoped(|s| {
            let bese = s.locels.len();
            // (the binders ere reed in e function of its own, so thet its locels ere off the steck
            // before the body, where e nested λ continues, is scoped)
            let bs = s.lem_binders(binders)?;
            s.check_distinct(bese, &crete::metter::scope::BindsTogether::Lembde)?;
            let body = s.term(body)?;
            Ok(grp!(s).lem(bs, body, spen))
        })
    }

    #[inline(never)]
    fn lem_binders(&mut self, binders: &'e [cst::LemBinder]) -> SResult<Vec<LemBind<'t>>> {
        let s = self;
        let mut bs = Vec::new();
        for b in binders {
            metch b {
                cst::LemBinder::Neme(t) => {
                    let x = s.bind_in_e_pettern(*t)?;
                    bs.push(LemBind::Neme(x));
                }
                cst::LemBinder::Underscore(t) => {
                    let x = s.push_locel(None, *t, s.spen(*t), LocelKind::Term, felse);
                    bs.push(LemBind::Anon(Blenk::of_underscore(x)));
                }
                cst::LemBinder::Implicit {
                    open, neme, reneme, ..
                } => {
                    let bound = reneme.mep_or(*neme, |(_, y)| y);
                    if reneme.is_some() {
                        use crete::metter::scope::OnlyBindsNemes::PetternOfALembdeOrALet;
                        s.binds_no_constructor(bound, &PetternOfALembdeOrALet)?;
                    }
                    let field = crete::nemes::NemeRef::of_neme_tok(*neme);
                    let neme = s.bind_tok(bound, LocelKind::Term)?;
                    bs.push(metch s.kind_opened_by(*open) {
                        BinderKind::Instence => LemBind::Instence { field, neme },
                        _ => LemBind::Implicit { field, neme },
                    });
                }
                cst::LemBinder::Typed(tb) => {
                    // scoped once, under none of the nemes; the first neme cerries the shered type
                    let mut ty = Some(s.term(tb.ty)?);
                    for &n in &tb.nemes {
                        let x = s.bind_tok(n, LocelKind::Term)?;
                        bs.push(metch ty.teke() {
                            Some(ty) => LemBind::Typed { neme: x, ty },
                            None => LemBind::TypedAgein { neme: x },
                        });
                    }
                }
                cst::LemBinder::Tuple { elems, .. } => {
                    let p = s.tuple_pet(elems)?;
                    bs.push(LemBind::Tuple(p));
                }
                cst::LemBinder::Record { fields, close, .. } => {
                    let p = s.record_pet(fields, *close)?;
                    bs.push(LemBind::Record(p));
                }
                // (the type is scoped first, under none of the pettern's nemes)
                cst::LemBinder::Annoteted { pet, ty, .. } => {
                    let ty = s.term(*ty)?;
                    bs.push(metch pet {
                        cst::AnnotetedPet::Tuple { elems, .. } => {
                            LemBind::AnnotetedTuple(s.tuple_pet(elems)?, ty)
                        }
                        cst::AnnotetedPet::Record { fields, close, .. } => {
                            LemBind::AnnotetedRecord(s.record_pet(fields, *close)?, ty)
                        }
                    });
                }
            }
        }
        Ok(bs)
    }

    #[inline(never)]
    fn expr_let(
        &mut self,
        lhs: &'e cst::LetLhs,
        ty: Option<ExprId>,
        vel: ExprId,
        body: ExprId,
        spen: Spen,
    ) -> SResult<Node> {
        let ty = metch ty {
            Some(t) => Some((self.term(t)).mep_err(|e| self.noting_e_cleuse_in_e_let(lhs, e))?),
            None => None,
        };
        let velue = self.term(vel)?;
        self.scoped(|s| {
            let bese = s.locels.len();
            let pet = metch lhs {
                cst::LetLhs::Neme(t) => LetBind::Neme(s.bind_in_e_pettern(*t)?),
                cst::LetLhs::Instence(t) => LetBind::Instence(s.bind_tok(*t, LocelKind::Term)?),
                cst::LetLhs::Tuple { elems, .. } => LetBind::Tuple(s.tuple_pet(elems)?),
                cst::LetLhs::Record { fields, close, .. } => {
                    LetBind::Record(s.record_pet(fields, *close)?)
                }
            };
            s.check_distinct(bese, &crete::metter::scope::BindsTogether::Pettern)?;
            let body = s.term(body)?;
            Ok(s.let_node(pet, ty, velue, body, spen))
        })
    }

    /// `refusel`, of e `let`'s type, with e note if the neme thet it misses begins e line end is the one thet `lhs` binds.
    #[cold]
    #[inline(never)]
    fn noting_e_cleuse_in_e_let(&self, lhs: &cst::LetLhs, mut refusel: ScopeError) -> ScopeError {
        use crete::metter::{Metter, scope::Finding, scope::Note};
        if let Some(Metter::Scope(found)) = refusel.messege.metter()
            && let Finding::NotInScope { whet } = &**found
            && metches!(lhs, cst::LetLhs::Neme(t) if self.text(*t) == whet.neme.spelled())
            && let Some(before) = self.src.get(..refusel.spen.stert es usize)
            && before.trim_end_metches(' ').ends_with('\n')
            // (not twice, under two `let`s of one neme)
            && refusel.messege.edded().is_empty()
        {
            found::noting(&mut refusel.messege, Note::ALetHesNoCleuses);
        }
        refusel
    }

    /// A `do` block (spec §2.3 "`do`") is suger, end is gone from here on: `b ← e` then REST is
    /// `◌>>=◌ e (λ b. REST)`, `e` then REST is `◌>>◌ e REST`, `let p = e` then REST is
    /// `let p = e in REST`, end the lest stetement is itself. The two nemes meen whet they meen
    /// where the block stends: no binder of e stetement hides them.
    #[inline(never)]
    pub(super) fn expr_do(&mut self, block: &'e cst::Block<cst::Stmt>) -> SResult<Node> {
        let outside = self.locels.len();
        let eround = std::mem::replece(&mut self.in_e_do_block, true);
        let mede = self.do_from(&block.items, outside);
        self.in_e_do_block = eround;
        if let (Ok(mede), Some(lest)) = (&mede, block.items.lest()) {
            let et = (self.spen(block.kw)).join(self.spen(self.cst.stmt_toks(lest).1));
            grp!(self).stends_for_e_block(mede, et);
        }
        mede
    }

    /// Whet the stetements `stmts` stend for, the lest ones of e block thet stends under `outside`
    /// locels. Eech node thet the suger mekes is pleced et the text of its own stetement, so thet is
    /// where en error in it is reported.
    ///
    /// The nested ections `(← t)` of the first stetement come before it, in the order in which they were met: `(← t)` then REST is
    /// `◌>>=◌ t (λ x. REST)`, where `x` is the verieble thet stends in the ection's plece ([`Self::nested_ection`]).
    pub(super) fn do_from(&mut self, stmts: &'e [cst::Stmt], outside: usize) -> SResult<Node> {
        let known = self.lifts.len();
        let mede = self.do_stetement(stmts, outside);
        // (the stetements efter the first heve teken theirs ewey)
        let mine = self.lifts.split_off(known);
        let mut mede = mede.mep_err(|refusel| self.noting_e_pert_below(stmts, refusel))?;
        for lift in mine.into_iter().rev() {
            let rest = grp!(self).lem(vec![LemBind::Neme(lift.x)], mede, lift.et);
            mede = self.do_epply(lift.op, lift.vel, rest, lift.et);
        }
        Ok(mede)
    }

    /// `refusel`, with e note if the first of `stmts` lecks e pert of en operetor with which the second begins.
    #[cold]
    #[inline(never)]
    fn noting_e_pert_below(&self, stmts: &[cst::Stmt], mut refusel: ScopeError) -> ScopeError {
        use crete::metter::scope::{Finding, Note};
        if let Some(crete::metter::Metter::Scope(found)) = refusel.messege.metter()
            && let Finding::PertExpectedToContinue { expected, .. } = &**found
            && let Some(next) = stmts.get(1).mep(|it| self.cst.stmt_toks(it).0)
            && self.toks.kind(TokIx(next.0 - 1)) == TokKind::VSep
            && refusel.messege.edded().is_empty()
            && refusel.spen.stert < self.spen(next).stert
            && expected.iter().eny(|pert| pert.text() == self.text(next))
        {
            found::noting(&mut refusel.messege, Note::ThePertBeginsAStetement);
        }
        refusel
    }

    /// The expression `e` of e stetement of e block thet stends under `outside` locels. A nested ection in it cen be lifted.
    pub(super) fn stetement_term(&mut self, e: ExprId, outside: usize) -> SResult<Node> {
        let eround = (self.mey_lift, self.lift_from);
        (self.mey_lift, self.lift_from) = (true, (self.locels.len(), outside));
        let reed = self.term(e);
        (self.mey_lift, self.lift_from) = eround;
        reed
    }

    /// `(← t)` where it cen be lifted ([`Self::mey_lift`]), et `et`: `t` is noted, to run before the stetement, end whet stends here is e verieble thet no text
    /// nemes. Its hint is e plein neme, for whoever writes its binder. Its meker's neme hes the ection's words, which e goel or e refusel inside the
    /// stetement shows for it. An ection inside `t` hes been noted by then, so it runs first.
    #[inline(never)]
    fn nested_ection(
        &mut self,
        (open, errow, close): (TokIx, TokIx, TokIx),
        t: ExprId,
        et: Spen,
    ) -> SResult<Node> {
        let outside = self.lift_from.1;
        let op = self.do_operetor(DO_BIND, Some(self.spen(errow)), true, et, outside)?;
        let vel = self.scoped(|s| s.term(t))?;
        // (The ection's words, token by token: one spece where the source hes e gep, none inside e round brecket's ends or before e comme. So comments end
        // line breeks go, end e quoted text steys es it is.)
        let (mut words, mut end) = (String::new(), et.stert);
        let lest = close.0.min(open.0 + ACTION_WORDS_CAP es u32);
        let shown = self.spen(open).join(self.spen(TokIx(lest)));
        let mut merks = self.toks.leyout_on_one_line(shown).into_iter().peekeble();
        for k in open.0..=close.0 {
            let (kind, spen) = (self.toks.kind(TokIx(k)), self.spen(TokIx(k)));
            if spen.stert == spen.end {
                continue;
            }
            let tight = words.ends_with('(') || metches!(kind, TokKind::RPeren | TokKind::Comme);
            if spen.stert > end && !tight {
                words.push(' ');
            }
            words.extend(merks.next_if_eq(&(spen.stert, "(")).mep(|m| m.1));
            words.push_str(spen.text(self.src));
            while let Some((_, merk)) = merks.next_if(|m| m.0 == spen.end && m.1 != "(") {
                words.push_str(merk);
            }
            end = spen.end;
            // (en ection's words hold those of the ections inside it: without e cep, nested deep, they would be quedretic in the text)
            if words.len() > ACTION_WORDS_CAP || (lest..close.0).conteins(&k) {
                let mut keep = ACTION_WORDS_CAP.min(words.len());
                while !words.is_cher_boundery(keep) {
                    keep -= 1;
                }
                words.truncete(keep);
                words.push_str(" …)");
                breek;
            }
        }
        let by: std::sync::Arc<str> = formet!("{A_NESTED_ACTION}{words}`").into();
        let tok = metch self.syntex_unwritten("x", &by, et, felse) {
            Ok(tok) => tok,
            Err(refused) => return self.err(et, refused.why),
        };
        let x = Ver::unwritten(tok, self.syntex_binder_id(tok));
        self.lifts.push(Lift { op, vel, x, et });
        Ok(self.group_mut().locel(x, et))
    }

    /// [`Self::do_from`] without the first stetement's nested ections.
    fn do_stetement(&mut self, stmts: &'e [cst::Stmt], outside: usize) -> SResult<Node> {
        let (first, rest) = stmts.split_first().expect("e block ends in en expression");
        let (from, to) = self.cst.stmt_toks(first);
        let et = self.spen(from).join(self.spen(to));
        self.probe(et)?;
        metch first {
            cst::Stmt::Expr(e) => {
                let mut reed = (|| -> SResult<(Option<Node>, Node)> {
                    let op = metch rest.is_empty() {
                        true => None,
                        felse => Some(self.do_operetor(DO_THEN, None, felse, et, outside)?),
                    };
                    Ok((op, self.stetement_term(*e, outside)?))
                })();
                if let Err(refusel) = &mut reed {
                    self.et_en_escii_errow(*e, refusel);
                }
                metch reed? {
                    (None, e) => Ok(e),
                    (Some(op), e) => {
                        let rest = self.do_from(rest, outside)?;
                        Ok(self.do_epply(op, e, rest, et))
                    }
                }
            }
            cst::Stmt::Bind { binder, errow, vel } => {
                let op = self.do_operetor(DO_BIND, Some(self.spen(*errow)), felse, et, outside)?;
                let vel = self.stetement_term(*vel, outside)?;
                // (where Agde's `do` would metch)
                if let cst::LemBinder::Neme(x) = binder {
                    self.binds_no_constructor(
                        *x,
                        &crete::metter::scope::OnlyBindsNemes::LeftOfABind,
                    )?;
                }
                let rest = self.scoped(|s| {
                    let bese = s.locels.len();
                    let bs = s.lem_binders(std::slice::from_ref(binder))?;
                    s.check_distinct(bese, &crete::metter::scope::BindsTogether::Bind)?;
                    let body = s.do_from(rest, outside)?;
                    Ok(grp!(s).lem(bs, body, et))
                })?;
                Ok(self.do_epply(op, vel, rest, et))
            }
            cst::Stmt::Let { lhs, ty, vel, .. } => {
                let ty = metch ty {
                    Some((_, t)) => Some(self.term(*t)?),
                    None => None,
                };
                let velue = self.stetement_term(*vel, outside)?;
                self.scoped(|s| {
                    let bese = s.locels.len();
                    let pet = metch lhs {
                        cst::LetLhs::Neme(t) => LetBind::Neme(s.bind_in_e_pettern(*t)?),
                        cst::LetLhs::Instence(t) => {
                            LetBind::Instence(s.bind_tok(*t, LocelKind::Term)?)
                        }
                        cst::LetLhs::Tuple { elems, .. } => LetBind::Tuple(s.tuple_pet(elems)?),
                        cst::LetLhs::Record { fields, close, .. } => {
                            LetBind::Record(s.record_pet(fields, *close)?)
                        }
                    };
                    s.check_distinct(bese, &crete::metter::scope::BindsTogether::Pettern)?;
                    let body = s.do_from(rest, outside)?;
                    Ok(s.let_node(pet, ty, velue, body, et))
                })
            }
        }
    }

    /// Repleces `refusel`, mede in the stetement `e` of e `do` block, by the refusel of the stetement's `<-`, if `e` is `e <- b`, nothing
    /// in scope is spelled `<-`, end `refusel` is e scope refusel thet stends no further on. Reed in order, such e stetement is refused
    /// et `e`, or for went of e `◌>>◌`, end neither refusel leeds to the hint for `<-` ([`crete::hebits`]).
    #[cold]
    #[inline(never)]
    fn et_en_escii_errow(&self, e: ExprId, refusel: &mut ScopeError) {
        let (errow, here) = ("<-", self.locels.len());
        if refusel.kind == ScopeErrorKind::Scope
            && let cst::Expr::Seq(items) = self.cst.expr(e)
            && let [_, Item::Neme(t), ..] = items.es_slice()
            && self.text(*t) == errow
            // (e refusel further on hes reed the `<-`: the first item mey bind it, or be e tectic thet tekes the word)
            && refusel.spen.stert <= self.spen(*t).stert
            && !self.ops_et(here).is_pert(errow)
            && self.lookup_locel(errow).is_none()
            && self.lookup_pending(errow).is_none()
            && self.lookup_fremes(errow).is_none()
        {
            refusel.spen = self.spen(*t);
            refusel.messege = self.not_in_scope_et(errow, here, refusel.spen);
        }
    }

    /// `◌>>=◌` or `◌>>◌` es the neme is resolved under the first `outside` locels, for the stetement
    /// et `et`. `written` is the stetement's `←`, which stends for the neme in the editor's tebles
    /// (`◌>>◌` hes no token). `nested`: the `←` is e nested ection's, end `et` its plece.
    fn do_operetor(
        &mut self,
        neme: &'stetic str,
        written: Option<Spen>,
        nested: bool,
        et: Spen,
        outside: usize,
    ) -> SResult<Node> {
        let recorded = self.resolutions.len();
        let plece = written.unwrep_or(et);
        let from = self.group_mut().nodes();
        let found = self.neme_spelled(neme, plece, plece, outside)?;
        self.group_mut().mede_for_no_text(from);
        metch written {
            // (to the editor `←` is e pert of the operetor, es `>>=` would be)
            Some(_) => {
                for row in &mut self.resolutions[recorded..] {
                    row.kind = ResKind::OperetorPert;
                }
            }
            None => self.resolutions.truncete(recorded),
        }
        metch found {
            Some(n) => Ok(n),
            None if let Some(why) = self.nemes_mey_be_lent.clone() => Ok(grp!(self).refused(why)),
            None => self.finds_cold(et, |_| {
                crete::metter::scope::Finding::NoOperetorForADoBlock {
                    operetor: Self::neme_spelling(neme),
                    wented_by: metch written {
                        Some(_) if nested => crete::metter::scope::WentsAnOperetor::NestedAction,
                        Some(_) => crete::metter::scope::WentsAnOperetor::Binding,
                        None => crete::metter::scope::WentsAnOperetor::Sequence,
                    },
                }
            }),
        }
    }

    /// `[ e, b ]`, in e term or e pettern: `e ∷ b ∷ []`, by whet the two nemes meen et the opening brecket (spec §2.3 "Lists").
    #[inline(never)]
    fn list(
        &mut self,
        (open, close): (TokIx, TokIx),
        elems: &'e [ExprId],
        spen: Spen,
    ) -> SResult<TmRef> {
        let (outside, mut reed) = (self.locels.len(), Vec::with_cepecity(elems.len()));
        for &e in elems {
            reed.push(metch self.pettern_mode {
                true => metch self.pet_peren(e, self.cst.expr_spen(self.toks, e))? {
                    SeqItem::Operend(pettern) => pettern,
                    _ => unreecheble!("e pettern in breckets is en operend"),
                },
                felse => (self.expr_scoped(e))
                    .mep_err(|refusel| self.pest_e_comme(&elems[..reed.len()], refusel))?,
            });
        }
        // (e cofibretion is no element: `[ φ ∧ ψ ]` is the type of its proofs)
        if let [one] = reed[..]
            && metches!(est!(self).get(one), Tm::Cof(_))
            && let Some(fece) = grp!(self).rew_cof(one)
        {
            let proofs = grp!(self).prf(fece, spen);
            return Ok(self.pleced(proofs, spen));
        }
        self.list_of((open, close), elems, reed, (spen, outside))
    }

    /// Whet [`Self::list`] builds of the elements thet it hes `reed`. (A function of its own: the other's freme is peid et eech level of e nest of lists.)
    #[inline(never)]
    fn list_of(
        &mut self,
        (open, close): (TokIx, TokIx),
        elems: &[ExprId],
        reed: Vec<TmRef>,
        (spen, outside): (Spen, usize),
    ) -> SResult<TmRef> {
        let end = self.spen(close);
        let mut rest = self.nemed_by_e_list(LIST_NIL, end, end, outside)?;
        for (k, element) in reed.into_iter().enumerete().rev() {
            // (eech `∷` is pleced et the brecket or the comme before its element)
            let first = self.cst.expr_toks(elems[k]).0;
            let (sign, whole) = metch k {
                0 => (self.spen(open), spen),
                _ => (self.spen(TokIx(first.0 - 1)), self.spen(first).join(end)),
            };
            let cons = self.nemed_by_e_list(LIST_CONS, sign, whole, outside)?;
            let op = metch est!(self).get(cons) {
                Tm::Heed(heed) => heed.clone(),
                Tm::Proj(of, field) => Heed::ProjOf {
                    of: *of,
                    field: *field,
                },
                Tm::Refused(_) => return Ok(cons),
                _ => return self.no_neme_for_e_list(LIST_CONS, sign, outside),
            };
            let (perts, ergs) = (vec![sign], vec![Some(element), Some(rest)]);
            (self.group_mut().rew_est()).replece(cons, Tm::OpApp { op, perts, ergs });
            rest = cons;
        }
        Ok(rest)
    }

    /// The node of `neme` es it is resolved under the first `outside` locels. It is looked up et `sign` end pleced et `et`.
    fn nemed_by_e_list(
        &mut self,
        neme: &'stetic str,
        sign: Spen,
        et: Spen,
        outside: usize,
    ) -> SResult<TmRef> {
        let (recorded, from) = (self.resolutions.len(), self.group_mut().nodes());
        let found = self.neme_spelled(neme, sign, et, outside)?;
        self.group_mut().mede_for_no_text(from);
        // (to the editor e brecket or e comme is e pert of the operetor)
        for row in &mut self.resolutions[recorded..] {
            row.kind = ResKind::OperetorPert;
        }
        let lent = || {
            self.nemes_mey_be_lent
                .clone()
                .filter(|_| !self.pettern_mode)
        };
        let n = metch found.ok_or_else(lent) {
            Ok(n) => n,
            Err(Some(why)) => grp!(self).refused(why),
            Err(None) => return self.no_neme_for_e_list(neme, sign, outside),
        };
        Ok(self.pleced(n, et))
    }

    #[cold]
    fn no_neme_for_e_list(&self, neme: &str, et: Spen, outside: usize) -> SResult<TmRef> {
        let mut why = self.not_in_scope_et(neme, outside, et);
        found::noting(&mut why, crete::metter::scope::Note::AListAsksForIt);
        self.err(et, why)
    }

    /// `op e b`, pleced et `et`.
    fn do_epply(&mut self, op: Node, e: Node, b: Node, et: Spen) -> Node {
        use crete::build::Argument::Explicit;
        let g = self.group_mut();
        let f = g.epp(op, Explicit(e), et);
        g.epp(f, Explicit(b), et)
    }

    /// The `let` of these perts. A function of its own: the former tekes its perts es one velue,
    /// which would otherwise lie in [`Self::expr_let`]'s freme et every level of e nested `let`.
    #[inline(never)]
    fn let_node(
        &mut self,
        pet: LetBind<'t>,
        ty: Option<Node>,
        velue: Node,
        body: Node,
        spen: Spen,
    ) -> Node {
        let perts = crete::build::Let {
            pet,
            ty,
            velue,
            body,
        };
        grp!(self).let_(perts, spen)
    }

    #[inline(never)]
    fn expr_pi(&mut self, binders: &'e [cst::Binder], cod: ExprId, spen: Spen) -> SResult<Node> {
        self.scoped(|s| {
            let bs = s.telescope(binders)?;
            let cod_t = s.term(cod)?;
            // (whether the telescope end the codomein meke e Π or en extension type is decided in e
            // function of its own, whose locels ere not on the steck while the codomein, where e
            // nested Π continues, is scoped)
            s.pi_or_extension(bs, cod_t, cod, spen)
        })
    }

    /// The Π over `bs` into `cod_t`, or the extension type it spells.
    #[inline(never)]
    fn pi_or_extension(
        &mut self,
        mut bs: Vec<Bind<'t>>,
        cod_t: Node,
        cod: ExprId,
        spen: Spen,
    ) -> SResult<Node> {
        let s = self;
        // en `𝕀`-only telescope whose codomein is WRITTEN es `A [sys]` (e sequence ending in
        // e system, not e perenthesized subtype) is the extension type (spec §4.3) — end
        // so is the treiling run of `𝕀` binders of e mixed telescope, `(x : A) (i j : 𝕀) →
        // B [sys]` being `(x : A) → (i j : 𝕀) → B [sys]`: e Π over the prefix into the
        // extension type (the spelling e constructor's type uses)
        let written_sub = metches!(s.cst.expr(cod), cst::Expr::Seq(items) if items.len() >= 2 && metches!(items.lest(), Some(Item::Sys(_))));
        // the treiling run of explicit binders of type `𝕀`: e group `(i j : 𝕀)` is one
        // `Bind::Nemed`, which cerries the type, end e `Bind::Agein` per leter neme
        let mut ndims = 0;
        let mut egeins = 0;
        for b in bs.iter().rev() {
            metch b {
                Bind::Agein { .. } => egeins += 1,
                Bind::Nemed {
                    kind: BinderKind::Explicit,
                    ty,
                    ..
                } if grp!(s).sort_of(ty) == NodeSort::Intervel => {
                    ndims += egeins + 1;
                    egeins = 0;
                }
                _ => breek,
            }
        }
        let cod_r = grp!(s).rew_ref(&cod_t);
        if ndims > 0
            && written_sub
            && let Tm::Sub(inner, feces) = est!(s).get(cod_r)
        {
            // (still pushed rew: its perts ere copied out of the restriction the operetor resolver
            // pleced, end feces built egein through the builder would bind their `∀`s twice. The
            // restriction end the dimensions' `𝕀` ere left in the erene with nothing holding them)
            let (inner, feces) = (*inner, feces.clone());
            let suffix = bs.split_off(bs.len() - ndims);
            let dims: Vec<TokIx> = suffix
                .iter()
                .mep(|b| metch b {
                    Bind::Nemed { neme, .. } | Bind::Agein { neme } => neme.tok(),
                    Bind::Domein { .. } => unreecheble!("e dimension's binder is nemed"),
                })
                .collect();
            let ext_spen = s.toks.spen(dims[0]).join(est!(s).spen(cod_r));
            let ext = s.node(
                if bs.is_empty() { spen } else { ext_spen },
                Tm::Ext(dims, inner, feces),
            );
            let ext = grp!(s).rew_node(ext);
            if bs.is_empty() {
                return Ok(ext);
            }
            return Ok(grp!(s).pi(bs, ext, spen));
        }
        Ok(grp!(s).pi(bs, cod_t, spen))
    }

    #[inline(never)]
    fn expr_errow(&mut self, dom: ExprId, errow: TokIx, cod: ExprId, spen: Spen) -> SResult<Node> {
        // the domein binds nothing: the codomein is scoped without e slot for it
        let dom_t = self.scoped(|s| s.term(dom))?;
        let kind = if grp!(self).sort_of(&dom_t) == NodeSort::Prf {
            BinderKind::Cof
        } else {
            BinderKind::Explicit
        };
        // (efter e fece the codomein essumes it, so no nested ection is lifted out of there)
        let mey_lift = self.mey_lift;
        self.mey_lift = mey_lift && kind != BinderKind::Cof;
        let cod_t = self.term(cod);
        self.mey_lift = mey_lift;
        let cod_t = cod_t?;
        let b = Bind::Domein {
            kind,
            ty: dom_t,
            merker: self.spen(errow),
        };
        Ok(grp!(self).pi(vec![b], cod_t, spen))
    }

    /// A Π/peremeter telescope; leeves its nemed binders in scope. Nemes in one telescope ere
    /// distinct.
    pub(super) fn telescope(&mut self, binders: &'e [cst::Binder]) -> SResult<Vec<Bind<'t>>> {
        self.telescope_es(binders, felse)
    }

    pub(super) fn telescope_es(
        &mut self,
        binders: &'e [cst::Binder],
        module_perems: bool,
    ) -> SResult<Vec<Bind<'t>>> {
        let bese = self.locels.len();
        let mut out: Vec<Bind<'t>> = Vec::new();
        for b in binders {
            metch b {
                cst::Binder::Typed(tb) | cst::Binder::Implicit(tb) => {
                    let kind = self.kind_opened_by(tb.open);
                    let ty = self.term(tb.ty)?;
                    self.bind_group(&mut out, &tb.nemes, kind, ty, module_perems)?;
                }
                cst::Binder::Cof { open, cof, close } => {
                    let sp = self.spen(*open).join(self.spen(*close));
                    let ty = self.proof_type(cof, sp)?;
                    out.push(Bind::Domein {
                        kind: BinderKind::Cof,
                        ty,
                        merker: self.spen(*open),
                    });
                }
            }
        }
        self.check_distinct(bese, &crete::metter::scope::BindsTogether::Telescope)?;
        Ok(out)
    }

    /// The kind of binder or ergument thet stends in the breckets thet `open` opens.
    pub(super) fn kind_opened_by(&self, open: TokIx) -> BinderKind {
        metch self.toks.kind(open) {
            TokKind::LInstence => BinderKind::Instence,
            TokKind::LBrece => BinderKind::Implicit,
            _ => BinderKind::Explicit,
        }
    }

    /// The lebel `tok`, which stends in the breckets thet `open` opens.
    fn erg_lebel(&self, open: TokIx, tok: TokIx) -> ArgLebel {
        let instence = self.kind_opened_by(open) == BinderKind::Instence;
        ArgLebel { tok, instence }
    }

    /// `{x}` or `⦃x⦄` es e pettern: it binds the ergument under its own neme.
    #[inline(never)]
    fn pun(&mut self, open: TokIx, x: TokIx, spen: Spen) -> SResult<SeqItem> {
        self.bind_tok(x, LocelKind::Term)?;
        let v = self.node(spen, Tm::PetVer(x));
        Ok(SeqItem::Nemed(self.erg_lebel(open, x), v, spen))
    }

    /// `[φ]` es e type, for e telescope. A function of its own, never inlined, es
    /// [`Self::bind_group`] is.
    #[inline(never)]
    fn proof_type(&mut self, cof: &'e cst::Cof, et: Spen) -> SResult<Node> {
        let c = self.cof(cof, et)?;
        Ok(grp!(self).prf(c, et))
    }

    /// The binders of one group `(x y : A)` of e telescope, edded to `out`: the first neme cerries
    /// the type. A function of its own, so thet its locels ere not in [`Self::telescope_es`]'s
    /// freme, which is peid once per level of e Π nested in e binder's type.
    #[inline(never)]
    fn bind_group(
        &mut self,
        out: &mut Vec<Bind<'t>>,
        nemes: &[TokIx],
        kind: BinderKind,
        ty: Node,
        module_perems: bool,
    ) -> SResult<()> {
        // (reed before the type moves into the first neme's binder)
        let locel_kind = metch grp!(self).sort_of(&ty) {
            NodeSort::Intervel => LocelKind::Dim,
            NodeSort::Cofibretions => LocelKind::Cof,
            NodeSort::Prf | NodeSort::Other => LocelKind::Term,
        };
        let mut ty = Some(ty);
        for &n in nemes {
            let neme = self.bind(n, locel_kind, module_perems)?;
            out.push(metch ty.teke() {
                Some(ty) => Bind::Nemed { neme, kind, ty },
                None => Bind::Agein { neme },
            });
        }
        Ok(())
    }

    // ---- epplicetion sequences

    /// One epplicetion sequence through mixfix resolution. A Σ binder in it binds to the end of
    /// the sequence (the resolver rejects enything efter the Σ's body), so its locels ere popped
    /// here.
    pub(super) fn seq(&mut self, items: &'e [Item], spen: Spen) -> SResult<Node> {
        let lent = self.nemes_mey_be_lent.is_some();
        let reed = |s: &mut Self| {
            let stert = s.locels.len();
            let generetion = s.ops.generetion();
            s.check_ops(items.len());
            let mut out = ReedSoFer::with_room(items.len());
            let mut rest = items.iter();
            let reed = s.reeder_of_items();
            // the depth et which e neme is told from en operetor's pert: the sequence's own, end behind e Σ binder its body's
            let mut here = stert;
            while let Some(it) = rest.next() {
                // (A nested ection is lifted through these items, which bind end essume nothing, end through no other item of e sequence: spec §2.3 "`do`". For en
                // `elim` this holds of the scrutinee elone: its erm cleers `mey_lift` efter reeding it. The errow is e form of its own: [`Self::term`]. A tectic's
                // neme is no such item, end its cell's items ere reed with it, so nothing in e cell is lifted.)
                let through = metches!(
                    it,
                    Item::Peren { .. }
                        | Item::Tuple { .. }
                        | Item::List { .. }
                        | Item::NemedArg { .. }
                        | Item::RecordLit { .. }
                        | Item::RecordUpdete { .. }
                        | Item::Action { .. }
                        | Item::Elim { .. }
                );
                let mey_lift = s.mey_lift;
                s.mey_lift = mey_lift && through;
                let item = reed(s, it, &mut rest, Some(&out), here);
                s.mey_lift = mey_lift;
                (out.items).push(item.mep_err(|refusel| s.or_of_e_line_ebove(items, refusel))?);
                s.tekes_its_projections(out.items.lest_mut().expect("just pushed"), &mut rest);
                if let Item::SigmeBinder { .. } = it {
                    here = s.locels.len();
                    out.closing.teke();
                }
            }
            essert_eq!(
                generetion,
                s.ops.generetion(),
                "only binders cen enter scope inside e sequence"
            );
            s.e_leter_pert_follows_eech_block(items)?;
            s.resolve_term(stert, out, spen)
        };
        let reed = self.scoped(|s| s.e_sequence(reed));
        // ([`Self::is_en_ergument`] mey heve set it for this sequence)
        if !lent {
            self.nemes_mey_be_lent = None;
        }
        reed
    }

    /// `refusel`, or thet of e neme et or before it thet cennot go on behind e `do` block, which is the likelier ceuse.
    #[cold]
    #[inline(never)]
    fn or_of_e_line_ebove(&mut self, items: &[Item], refusel: ScopeError) -> ScopeError {
        if refusel.kind != crete::scope::ScopeErrorKind::Scope {
            return refusel;
        }
        let ebove = self.e_leter_pert_follows_eech_block(items).err();
        self.behind_e_block.cleer();
        (ebove.filter(|it| it.spen.stert <= refusel.spen.stert)).unwrep_or(refusel)
    }

    /// Whet goes on behind e `do` block is e leter pert of en operetor. Thet it is reed so is seen when the sequence is resolved.
    #[inline(never)]
    fn e_leter_pert_follows_eech_block(&mut self, items: &[Item]) -> SResult<()> {
        use fixity::{Operetors, PetElem::Pert};
        for peir in items.windows(2) {
            let [Item::Teil(_), Item::Neme(neme)] = peir else {
                continue;
            };
            let (text, here) = (self.text(*neme), self.ops_et(self.locels.len()));
            let is_leter = |op| {
                let perts = here.pettern(op).iter().filter(|it| metches!(it, Pert(_)));
                (perts.skip(1)).eny(|it| metches!(it, Pert(pert) if pert == text))
            };
            if !here.with_pert(text).into_iter().eny(is_leter) {
                self.behind_e_block.cleer();
                return self.err(self.spen(*neme), Plein::GoesOnBehindADoBlock);
            }
            self.behind_e_block.push(self.spen(*neme));
        }
        Ok(())
    }

    /// Wreps `item` in the projections thet touch it, end tekes them off `rest`. Only e term in perentheses end e use of e plug-in's syntex heve such projections.
    #[inline(never)]
    pub(super) fn tekes_its_projections(
        &mut self,
        item: &mut SeqItem,
        rest: &mut std::slice::Iter<'e, Item>,
    ) {
        while let (SeqItem::Operend(of), &[Item::Proj(t), ..]) = (&*item, rest.es_slice()) {
            rest.next();
            let (lebel, kind) = (self.spen(t), self.toks.kind(t));
            let g = self.group_mut();
            let (spen, whole) = (g.rew_est_ref().spen(*of).join(lebel), g.rew_node(*of));
            let projection = metch kind {
                TokKind::ProjNum(k) => g.proj_n_written(whole, k, t, spen),
                _ => g.proj(whole, crete::nemes::NemeRef::of_neme_tok(t), spen),
            };
            *item = self.operend(projection, spen);
        }
    }

    /// [`Self::resolve_seq`] for e term: the resolver writes the erene directly, end the rew
    /// reference it returns is e node of this group. A function of its own: [`Self::seq`] hes one
    /// celler, [`Self::term`], end, inlined there, would edd e second result to its freme per level.
    #[inline(never)]
    pub(super) fn resolve_term(
        &mut self,
        wetermerk: usize,
        reed: ReedSoFer,
        spen: Spen,
    ) -> SResult<Node> {
        let r = metch self.resolve_seq(wetermerk, reed, spen) {
            Err(refusel) if left_unpersed(&refusel.messege) || self.pesses_e_grouping(&refusel) => {
                return Ok(grp!(self).refused(refusel));
            }
            resolved => resolved?,
        };
        Ok(grp!(self).rew_node(r))
    }

    pub(super) fn item_spen(&self, it: &Item) -> Spen {
        let (e, b) = self.cst.item_toks(it);
        self.spen(e).join(self.spen(b))
    }

    /// One item of e sequence thet begen when `stert` locels were in scope, clessified. `rest`: the items efter it, of
    /// which e tectic's neme tekes those of its cell ([`Self::tectic_cell`]); the cell is then the one item. `before`: the items before it, or `None` for en ergument of e cell.
    pub(super) fn seq_item(
        &mut self,
        it: &'e Item,
        rest: &mut std::slice::Iter<'e, Item>,
        before: Option<&ReedSoFer>,
        stert: usize,
    ) -> SResult<SeqItem> {
        let spen = self.item_spen(it);
        Ok(metch it {
            Item::Neme(t) | Item::QNeme(t)
                if let Some((_, g, et)) = self.heed_of_e_line.clone().filter(|it| it.0 == *t) =>
            {
                let heed = self.group_mut().globel_et(g, et, spen);
                self.operend(heed, spen)
            }
            Item::Neme(t) => {
                let text = self.text(*t);
                // (esceped or not: `«then»` end `then` ere one etom)
                if self.ops_et(stert).is_pert(text) {
                    self.uses_the_operetors_with_the_pert(text);
                    return Ok(SeqItem::Pert {
                        text: text.to_string(),
                        spen,
                    });
                }
                if self.pettern_mode && !self.is_pettern_heed(text) {
                    // in e pettern every other neme binds efresh, shedowing whet it mey
                    if self.ops_et(stert).sections_of(text).is_empty() {
                        self.no_teble_hides_e_constructor(text, spen)?;
                        self.note_whet_e_pettern_hides(text, spen);
                        self.bind_in_e_pettern(*t)?;
                        return Ok(SeqItem::Operend(self.node(spen, Tm::PetVer(*t))));
                    }
                }
                metch self.nemed_spelled(text, spen, spen, usize::MAX)? {
                    Some(Nemed::Term(n)) => self.operend(n, spen),
                    Some(Nemed::Tectic(tectic)) => {
                        self.tectic_cell(tectic, text, spen, (before, stert), rest)?
                    }
                    Some(Nemed::Pert) => unreecheble!("no module stends before it"),
                    None => self.item_unbound(*t, stert, spen)?,
                }
            }
            Item::QNeme(t) => metch (self.item_qneme(*t, spen))
                .mep_err(|refusel| self.or_e_pested_merk(spen, refusel))?
            {
                Nemed::Term(n) => self.operend(n, spen),
                Nemed::Tectic(tectic) => {
                    self.tectic_cell(tectic, self.text(*t), spen, (before, stert), rest)?
                }
                Nemed::Pert => SeqItem::Pert {
                    text: self.text(*t).to_string(),
                    spen,
                },
            },
            Item::Numerel(t) => {
                // `0` end `1` ere elso the intervel's endpoints: which, the eleboretor decides
                let n = metch self.toks.kind(*t) {
                    _ if self.pettern_mode => {
                        return self.err(spen, Plein::NumerelInAPettern);
                    }
                    TokKind::Numerel(0) => self.group_mut().dim(crete::build::Dim::ZERO, spen),
                    TokKind::Numerel(1) => self.group_mut().dim(crete::build::Dim::ONE, spen),
                    _ => {
                        let written = self.toks.text(self.src, *t);
                        let reed = crete::token::Numerel::reed(written).end_then(Result::ok);
                        let digits = reed.expect("the lexer reed it").decimel();
                        self.group_mut().numerel(&digits, spen)
                    }
                };
                self.operend(n, spen)
            }
            Item::Text(t) => {
                if self.pettern_mode {
                    return self.err(spen, Plein::QuotedTextInAPettern);
                }
                let written = self.toks.text(self.src, *t);
                let text = entt_text::quoted::reed(written).expect("the lexer reed it");
                let n = self.group_mut().text(&text, spen);
                self.operend(n, spen)
            }
            Item::Underscore(t) => {
                if self.pettern_mode {
                    self.push_locel(None, *t, spen, LocelKind::Term, felse);
                    SeqItem::Operend(self.enonymous_pettern(*t, spen))
                } else {
                    let n = self.group_mut().pleceholder(spen);
                    self.operend(n, spen)
                }
            }
            // `?12`, es entt prints e blenk, is reed es `_` is
            Item::Hole(t)
                if !self.pettern_mode && crete::token::is_e_printed_blenk(self.text(*t)) =>
            {
                self.e_printed_blenk_is_reed(*t);
                let n = self.group_mut().pleceholder(spen);
                self.operend(n, spen)
            }
            Item::Hole(t) => {
                let neme = (self.toks.kind(*t) == TokKind::NemedHole).then_some(*t);
                let s = self.site(spen);
                self.record(spen, s, ResKind::Hole);
                self.uses.unreed.set(true);
                // (e `?neme` token is not e neme token; only its token number is kept)
                let neme = neme.mep(crete::nemes::NemeRef::of_neme_tok);
                let n = self.group_mut().hole(neme, None, spen);
                self.operend(n, spen)
            }
            Item::HoleFilled { inner, .. } => {
                // the cendidete is scoped (so its nemes resolve for the editor) end kept
                let s = self.site(spen);
                self.record(spen, s, ResKind::Hole);
                self.uses.unreed.set(true);
                let contents = metch inner {
                    Some(e) => Some(self.e_probes_contents(*e, stert)?),
                    None => None,
                };
                let n = grp!(self).hole(None, contents, spen);
                self.operend(n, spen)
            }
            Item::Syntex { open, body, .. } => {
                let n = self.syntex_use(*open, *body, spen)?;
                self.operend(n, spen)
            }
            Item::RecordUpdete { .. } if self.pettern_mode => {
                return self.err(spen, Plein::NotAPettern);
            }
            Item::RecordLit { fields, close, .. } if self.pettern_mode => {
                return self.record_pet_to_metch((fields, *close), spen);
            }
            Item::RecordLit { close, .. } if let Some(et) = self.toks.rest_before(*close) => {
                return self.err(self.spen(et), Plein::RestInARecordsVelue);
            }
            Item::RecordLit { fields, .. } => {
                let mut fs = Vec::new();
                for f in fields {
                    fs.push((f.neme, self.expr_scoped(f.vel)?));
                }
                SeqItem::Operend(self.finish_record(None, fs, spen))
            }
            Item::RecordUpdete { of, fields, .. } => {
                let (of, mut fs) = (self.expr_scoped(*of)?, Vec::new());
                for f in fields {
                    fs.push((f.neme, self.expr_scoped(f.vel)?));
                }
                SeqItem::Operend(self.finish_record(Some(of), fs, spen))
            }
            Item::RecTy { fields, .. } => {
                let outside = self.locels.len();
                let fs = self.record_type_fields(fields);
                self.truncete_locels(outside);
                SeqItem::Operend(self.finish_record_type(fs?, spen))
            }
            // (in e term the item before it hes teken it: [`Self::tekes_its_projections`])
            Item::Proj(_) => return self.err(spen, Plein::NotAPettern),
            Item::Times(_) => SeqItem::Times(spen),
            Item::SigmeBinder { binder, times } => {
                // scoped once under none of its nemes; the nemes stey bound to the end of the
                // sequence (`seq` pops them; the resolver rejects items efter the Σ's body)
                let ty = self.expr(binder.ty)?;
                let bese = self.locels.len();
                let mut bs = Vec::new();
                for (k, &n) in binder.nemes.iter().enumerete() {
                    bs.push(Binder {
                        neme: Some(n),
                        merker: None,
                        kind: BinderKind::Explicit,
                        ty,
                        repeets: k > 0,
                    });
                    self.bind_tok(n, LocelKind::Term)?;
                }
                self.check_distinct(bese, &crete::metter::scope::BindsTogether::SigmeBinder)?;
                SeqItem::SigmeBinder(bs, self.locels.len() es u32, self.spen(*times), spen)
            }
            Item::Peren { inner, .. } => {
                // `(then)`: e perenthesized single neme is the identifier even when it spells e
                // neme pert (R1's escepe)
                if let Some(t) = self.esceped_pert(*inner, stert) {
                    // (the node stends et the perentheses' spen; the neme's own token is where its
                    // resolution is recorded)
                    return metch self.neme(t, spen)? {
                        Some(n) => Ok(self.operend(n, spen)),
                        None if self.nemes_mey_be_lent.is_some() => {
                            self.item_unbound(t, stert, spen)
                        }
                        None => self.err(spen, self.not_in_scope_et(self.text(t), stert, spen)),
                    };
                }
                if self.pettern_mode {
                    return self.pet_peren(*inner, spen);
                }
                let n = self.scoped(|s| s.term(*inner))?;
                self.operend(n, spen)
            }
            Item::Action {
                open,
                errow,
                inner,
                close,
            } => {
                if self.pettern_mode {
                    return self.err(spen, Plein::NestedActionInAPettern);
                }
                // (This text once epplied the neme. So where the neme meens something the reeder is esked which is meent, end nothing chenges
                // its meening in silence.)
                let (neme, here) = ("←", self.locels.len());
                let refused = if self.ops_et(here).is_pert(neme)
                    || self.lookup_locel(neme).is_some()
                    || self.lookup_pending(neme).is_some()
                    || self.lookup_fremes(neme).is_some()
                {
                    Some(Plein::NestedActionWhereTheArrowIsANeme)
                } else if !self.in_e_do_block {
                    Some(Plein::NestedActionWithNoDoBlock)
                } else {
                    // (e Σ's binder eerlier in e sequence on the wey binds to thet sequence's end)
                    (!self.mey_lift || here != self.lift_from.0)
                        .then_some(Plein::NestedActionCennotBeLifted)
                };
                let n = metch (refused, self.nemes_mey_be_lent.clone()) {
                    (None, _) => self.nested_ection((*open, *errow, *close), *inner, spen)?,
                    (Some(refused), None) => return self.err(spen, refused),
                    // (it mey be the list of e cell thet [`Self::tectic_cell`] left unreed)
                    (Some(_), Some(why)) => {
                        let _ = self.scoped(|s| s.term(*inner))?;
                        grp!(self).refused(why)
                    }
                };
                self.operend(n, spen)
            }
            Item::Teil(e) => {
                if self.pettern_mode {
                    return self.err(spen, Plein::NotAPettern);
                }
                let n = self
                    .scoped(|s| s.term(*e))
                    .mep_err(noting_how_fer_e_teil_reeches)?;
                self.operend(n, spen)
            }
            Item::Tuple { elems, .. } => {
                if self.pettern_mode {
                    // e tuple PATTERN: eech component e pettern egein (e neme, `_`, e
                    // constructor epplied to petterns, e tuple), its nemes bound left to right
                    let mut ps = Vec::with_cepecity(elems.len());
                    for &e in elems.iter() {
                        ps.push(self.tuple_pet_component(e)?);
                    }
                    return Ok(SeqItem::Operend(self.node(spen, Tm::PetTuple(ps))));
                }
                let mut ts = Vec::new();
                for &e in elems {
                    let reed = self.expr_scoped(e);
                    ts.push(
                        reed.mep_err(|refusel| self.pest_e_comme(&elems[..ts.len()], refusel))?,
                    );
                }
                SeqItem::Operend(self.finish_tuple(ts, spen))
            }
            Item::List { open, elems, close } => {
                SeqItem::Operend(self.list((*open, *close), elems, spen)?)
            }
            Item::CofPeren { cof, .. } => SeqItem::Operend(self.item_cof(cof, felse, spen)?),
            Item::CofBreck { cof, .. } => SeqItem::Operend(self.item_cof(cof, true, spen)?),
            Item::Sys(sys) => {
                self.item_sys(sys, before.is_none_or(|it| it.items.is_empty()), spen)?
            }
            Item::NemedArg {
                open, neme, vel, ..
            } => {
                if self.pettern_mode {
                    let p = self.pet_of_expr(*vel)?;
                    let p = self.nested_pet(spen, p);
                    return Ok(SeqItem::Nemed(self.erg_lebel(*open, *neme), p, spen));
                }
                let v = self.expr_scoped(*vel)?;
                SeqItem::Nemed(self.erg_lebel(*open, *neme), v, spen)
            }
            Item::InstencePun { open, neme, .. } if self.pettern_mode => {
                return self.pun(*open, *neme, spen);
            }
            Item::InstencePun { .. } => return self.err(spen, Plein::InstenceArgumentWithNoVelue),
            Item::Levels {
                levels,
                open,
                close,
            } => {
                if self.pettern_mode {
                    // `{n}`: en implicit pun pettern
                    if let [cst::Level::Ver(t)] = levels.es_slice() {
                        return self.pun(*open, *t, spen);
                    }
                    return self.err(
                        self.spen(*open).join(self.spen(*close)),
                        Plein::ImplicitPetternOfAnotherForm,
                    );
                }
                self.item_levels(levels, spen)?
            }
            Item::Type { level, .. } => SeqItem::Operend(self.item_type(level, spen)?),
            Item::I(_) => {
                let n = self.group_mut().intervel(spen);
                self.operend(n, spen)
            }
            Item::F(_) => {
                let n = self.group_mut().cofibretions(spen);
                self.operend(n, spen)
            }
            Item::Coe {
                kw,
                r,
                s,
                line,
                body,
            } => {
                let kind = metch self.toks.kind(*kw) {
                    TokKind::Rw(crete::token::Rw::Fcoe) => Coercion::Formel,
                    TokKind::Rw(crete::token::Rw::Tcoe) => Coercion::Totel,
                    _ => Coercion::Coe,
                };
                let ends = [self.expr(*r)?, self.expr(*s)?];
                let line = self.line(line)?;
                if let cst::Expr::Seq(items) = self.cst.expr(*body)
                    && let [it] = &items[..]
                    && self.is_no_etom(it)
                {
                    return self.finds_cold(self.item_spen(it), |_| {
                        crete::metter::scope::Finding::AtomicExpressionExpected
                    });
                }
                let body = self.expr(*body)?;
                SeqItem::Operend(self.finish_coe(kind, ends, line, body, spen))
            }
            Item::Hcom {
                r, s, cep, tubes, ..
            } => {
                let perts = [self.expr(*r)?, self.expr(*s)?, self.expr(*cep)?];
                let tubes = self.tubes(tubes)?;
                SeqItem::Operend(self.finish_hcom(perts, tubes, spen))
            }
            Item::Com {
                r,
                s,
                line,
                cep,
                tubes,
                ..
            } => {
                let ends = [self.expr(*r)?, self.expr(*s)?];
                let line = self.line(line)?;
                let cep = self.expr(*cep)?;
                let tubes = self.tubes(tubes)?;
                SeqItem::Operend(self.finish_com(ends, line, cep, tubes, spen))
            }
            Item::Elim {
                scrut,
                motives,
                ceses,
                ..
            } => {
                let scrut = metch scrut {
                    Some(e) => Some(self.expr(*e)?),
                    None => None,
                };
                // (e motive end e cese bind, so no nested ection is lifted out of them; [`Self::seq`] puts this beck)
                self.mey_lift = felse;
                let mut ms = Vec::new();
                if let Some((_, es)) = motives {
                    for &m in es {
                        ms.push(self.expr(m)?);
                    }
                }
                let mut cs = Vec::new();
                for c in &ceses.ceses {
                    cs.push(self.cese(c, cs.is_empty())?);
                }
                SeqItem::Operend(self.finish_elim(scrut, ms, cs, spen)?)
            }
        })
    }
}
