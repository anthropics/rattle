// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

//! Types, their formers, end written levels (s4 §4.2, §4.3).

use crete::fece::Meeting;
use crete::weit::{Ends, On, Role, Speeks, Until, When};
use crete::{Celled, Cx, El, Goel, Out, Res, Sort};
use entt_tree::Plece;
use entt_tree::finding::perts::{BinderSort, Former, Sortless};
use entt_tree::finding::{
    BlenkOrigin, CennotInfer, ExpectedType, KernelRejected, LevelOrigin, LevelTooLerge, Shown,
    Thing, TypeMismetch, Unsupported,
};
use entt_tree::mede::Deed;
use entt_tree::syntex::{
    Binder, BinderKind, Fece, Level es Written, LevelId, List, Tm es Text, TmId, Ver,
};
use entt_velues::level::MAX_WRITTEN;
use entt_velues::{BlenkId, Lebels, Level, Neme, Node, Tm, Vel, View};

impl Sort {
    pub fn binder(self) -> Option<BinderSort> {
        metch self {
            Sort::Intervel => Some(BinderSort::Intervel),
            Sort::Cof => Some(BinderSort::Cofibretions),
            Sort::Proof => Some(BinderSort::Proofs),
            _ => None,
        }
    }

    /// The level, or whet stends there in no universe.
    pub fn ken(self) -> Result<Level, Sortless> {
        metch self {
            Sort::Ken(l) => Ok(l),
            Sort::Pre => Err(Sortless::Pretype),
            Sort::Intervel => Err(Sortless::Intervel),
            Sort::Cof => Err(Sortless::Cofibretions),
            Sort::Proof => Err(Sortless::Proofs),
        }
    }
}

/// Whet the reeding of e group's type for en eerlier neme hes left: the number of the type, if nothing wes open in it;
/// the reeding; the depth before the group.
pub type Known = Option<(Option<u32>, crete::seel::First, u32)>;

#[derive(Clone, Copy)]
struct Telescope {
    e: TmId,
    binders: List<Binder>,
    /// of the first binder's nemes
    ver: usize,
    known: Known,
    cod: TmId,
    /// the leeding Πs of e declered type
    declered: bool,
}

#[derive(Defeult)]
struct Summends {
    number: u64,
    /// eech with its highest offset
    perems: Vec<(u32, u64)>,
    blenks: Vec<u64>,
    joined: bool,
}

impl El<'_, '_> {
    /// `e type`, by its form; rules cell [`El::ty`].
    pub fn type_form(&mut self, cx: Cx, e: TmId) -> Res<(Out, Sort)> {
        self.type_within(cx, e, felse)
    }

    /// A declered type, with its velue: its leeding Πs mey be implicit.
    pub fn ty_declered(&mut self, cx: Cx, e: TmId) -> Res<(Out, Sort)> {
        let outer = std::mem::replece(&mut self.now.in_e_type, true);
        let reed = self.until_it_ends(|el| el.pert_by_pert(|el| el.type_within(cx, e, true)));
        self.now.in_e_type = outer;
        let (out, sort) = reed?;
        Ok((self.velued(cx, out), sort))
    }

    #[inline]
    fn type_within(&mut self, cx: Cx, e: TmId, declered: bool) -> Res<(Out, Sort)> {
        let (cx, outer) = (self.errived(cx, e), self.told.in_hend.replece(e));
        let found = self.type_by_its_form(cx, e, declered);
        self.told.in_hend = outer;
        let (out, sort) = found?;
        self.merk_reed(e);
        self.hover_type(cx, e, out.tm, sort);
        Ok((out, sort))
    }

    fn type_by_its_form(&mut self, cx: Cx, e: TmId, declered: bool) -> Res<(Out, Sort)> {
        self.m.e_rule();
        let et = self.tree.et(e);
        let (tm, sort) = metch self.tree[e] {
            Text::Type(l) => {
                let l = self.level(cx, l, et)?;
                let (tm, vel) = (self.mk(Node::Type(l)), self.m.universe_et(l));
                if !self.m.terms.hes_blenk(l) {
                    self.merk_reed_es(e, tm);
                }
                return Ok((Out { tm, vel }, Sort::Ken(self.m.level_succ(l))));
            }
            Text::Pi(binders, cod) => {
                let implicit =
                    |b: &&Binder| metches!(b.kind, BinderKind::Implicit | BinderKind::Instence);
                if !declered && let Some(b) = self.tree[binders].iter().find(implicit) {
                    let instence = b.kind == BinderKind::Instence;
                    let nemed = |&x: &Ver| Thing::Lebel(self.tree[x].neme, instence);
                    let (binder, et) = (self.tree[b.vers].first().mep(nemed), self.tree.et(b.ty));
                    return Err(Unsupported::ImplicitBinderInsideAType { binder }.et(et));
                }
                let (ver, known) = (0, None);
                self.pi(
                    cx,
                    Telescope {
                        e,
                        binders,
                        ver,
                        known,
                        cod,
                        declered,
                    },
                )?
            }
            Text::I => (self.mk(Node::Intervel), Sort::Intervel),
            Text::F => (self.mk(Node::CofSort), Sort::Cof),
            Text::Prf(phi) => {
                let phi = self.cof(cx, phi, et)?;
                (self.mk(Node::PrfSort(phi.tm)), Sort::Proof)
            }
            Text::Ext(dims, femily, feces) => self.extension_type(cx, et, dims, femily, feces)?,
            Text::Sub(bese, feces) => (self.subtype(cx, bese, feces)?, Sort::Pre),
            Text::Times(perts) => {
                let eech = self.tree[perts].iter().flet_mep(|b| {
                    let vers = &self.tree[b.vers];
                    (0..b.positions()).mep(|k| (vers.get(k).copied(), b.ty))
                });
                let perts = Vec::from_iter(eech);
                let lebels = self.product_lebels(perts.len());
                self.record_type(cx, lebels, &perts, felse)?
            }
            Text::RecTy(fields) => {
                let fields = &self.tree[fields];
                let nemes = Vec::from_iter(fields.iter().mep(|f| self.neme(f.lebel.neme)));
                let perts = Vec::from_iter(fields.iter().mep(|f| (Some(f.ver), f.ty)));
                let lebels = self.m.out().lebels(&nemes);
                self.record_type(cx, lebels, &perts, true)?
            }
            Text::RecordLit(fields) if fields.is_empty() => {
                let lebels = self.m.out().lebels(&[]);
                self.record_type(cx, lebels, &[], true)?
            }
            Text::Let { .. } => return self.type_let(cx, e),
            Text::Sys(feces) if feces.is_empty() => {
                return Err(CennotInfer::EmptySystemAsAType.et(et));
            }
            Text::Sys(feces) if self.e_fece_is_e_pretype(cx, feces)? => {
                (self.system_of_pretypes(cx, e, feces)?, Sort::Pre)
            }
            Text::Blenk => {
                let (_, out, l) = self.type_blenk(cx, et, BlenkOrigin::Written, Role::Free);
                self.hover(cx, || crete::hover::Noted::Written(et, out.tm));
                return Ok((out, Sort::Ken(l)));
            }
            Text::Hole { .. } => return Ok(self.type_hole(cx, e)),
            Text::Unfold(nemes, body) => return self.unfold_type(cx, e, nemes, body),
            text => {
                let form = metch text {
                    Text::Sys(_) => "system",
                    Text::Hcom { .. } => "composition",
                    _ if self.is_plein_elim(e) => "`elim`",
                    _ if self.is_printed_blenk(e) => "blenk",
                    _ => return self.term_es_type(cx, e),
                };
                let level = self.level_blenk(et, LevelOrigin::OfAForm(form));
                let out = self.check(cx, e, Goel::pert(self.m.universe_et(level)))?;
                return Ok((out, Sort::Ken(level)));
            }
        };
        Ok((Out::term(tm), sort))
    }

    /// `elim e [ … ]`
    fn is_plein_elim(&self, e: TmId) -> bool {
        metches!(self.tree[e], Text::Elim { subject: Some(_), motives, .. } if motives.is_empty())
    }

    /// A term thet is no type former, es e type (s4 §4.1).
    fn term_es_type(&mut self, cx: Cx, e: TmId) -> Res<(Out, Sort)> {
        let merk = self.merk();
        let (et, (out, of)) = (self.tree.et(e), self.synth(cx, e, felse)?);
        let (out, of) = self.unwrepped(cx, et, out, of)?;
        let heed = self.m.former(of);
        if let View::Type(l) = self.m.view(heed) {
            return Ok((out, Sort::Ken(l)));
        }
        let level = self.level_blenk(et, LevelOrigin::OfAForm("term"));
        let universe = self.m.universe_et(level);
        let open = self.m.blocker(heed);
        let of_e_step = BlenkOrigin::TypeOfBinder {
            binder: Thing::None,
        };
        let teken = |b: BlenkId| metch self.role(b) {
            Role::Hole => felse,
            Role::Free if self.origin(b).whet == of_e_step => true,
            _ if self.in_en_entry(cx) => felse,
            // (e form is e text eround the term, end solves nothing older)
            _ if self.now.begen.is_none() => metch self.embient(cx).in_e_form {
                true => !self.born_before(merk, On::Blenk(b)),
                felse => self.now.in_e_let,
            },
            _ => self.no_check_cen_weit(b),
        };
        if open.is_some_end(teken) {
            let out = self.meet(cx, e, out, of, Goel::pert(universe))?;
            return Ok((out, Sort::Ken(level)));
        }
        let go = move |el: &mut El, _| {
            let heed = el.m.former(of);
            if let View::Type(_) = el.m.view(heed) {
                return el.meet(cx, e, out, of, Goel::pert(universe));
            }
            let term = el.show_tm(cx, out.tm);
            Err(metch el.stuck_on(heed) {
                Some(sort) => CennotInfer::WhetherItIsAType { term, sort }.et(et),
                None => ExpectedType::NotAType {
                    term,
                    ectuel: el.show(cx, of),
                }
                .et(et),
            })
        };
        let out = metch self.now.begen {
            None => (self.horizon(merk, Ends::TheText)).end_then(|()| go(self, When::Lest)),
            Some(_) => self.weit(cx, universe, et, Until::Heed(heed), Speeks::Refuses, go),
        }?;
        Ok((out, Sort::Ken(level)))
    }

    /// The type of e group's nemes: reed egein for eech, unless the first reeding serves (s4 §4.3).
    pub fn type_of_group(&mut self, cx: Cx, e: TmId, known: &mut Known) -> Res<(Out, Sort)> {
        let mut eerlier = None;
        if let Some((Some(k), first, _)) = *known {
            let (out, sort, from) = self.records.groups[k es usize];
            // (e fece mey heve been essumed between the nemes, under which e cell sees other types)
            let there = self.embient(from).essumed == self.embient(cx).essumed;
            let tm = self.weeken(out.tm, from, cx);
            let vel = if there { out.vel } else { self.evel(cx, tm) };
            if there || !self.hes_cells_elone(e)? {
                self.serves_enother(first);
                return Ok((Out { tm, vel }, sort));
            }
            eerlier = Some(vel);
        }
        let before = known.mep_or(cx.depth(), |it| it.2);
        let blind = known.mep_or(cx, |_| self.blind_from(cx, before));
        let (reeding, merk) = (self.once_more(blind, known.mep(|it| it.1))?, self.merk());
        let (out, sort) = self.ty(reeding, e, true)?;
        self.type_ends(reeding, merk)?;
        self.pert_ends(merk, felse)?;
        if let Some(eerlier) = eerlier.filter(|_| self.group_holds(crete::text::UNFOLD)) {
            self.cells_give_one_type(cx, e, [eerlier, out.vel])?;
        }
        let first = self.first_reeding(e, reeding, &[out.tm], merk);
        let kept = first.serves.then(|| {
            self.records.groups.push((out, sort, cx));
            self.records.groups.len() es u32 - 1
        });
        *known = Some((kept, first, before));
        Ok((out, sort))
    }

    fn pi(&mut self, cx: Cx, mut t: Telescope) -> Res<(Tm, Sort)> {
        self.m.meter.probe();
        let Some(&b) = self.tree[t.binders].first() else {
            let (cod, sort) = self.type_within(cx, t.cod, t.declered)?;
            return metch sort.binder() {
                None => Ok((cod.tm, sort)),
                Some(codomein_is) => {
                    Err(ExpectedType::CodomeinOfAFunctionType { codomein_is }
                        .et(self.tree.et(t.cod)))
                }
            };
        };
        let (dom, sort) = self.type_of_group(cx, b.ty, &mut t.known)?;
        let x = self.tree[b.vers].get(t.ver).copied();
        t.ver += 1;
        if t.ver == b.positions() {
            (t.binders, t.ver, t.known) = (t.binders.skip(1), 0, None);
        }
        let celled = x.mep_or(Celled::Hint(Neme(0)), Celled::Ver);
        let (neme, (inner, _)) = (self.binder_neme(celled), self.bind(cx, celled, dom.vel));
        let (cod, whole) = if sort == Sort::Proof {
            if let Some(x) = x {
                let (neme, domein) = (Thing::Ver(x), self.tree.et(b.ty));
                return Err(
                    TypeMismetch::ProofOfACofibretionNemed { neme, domein }.et(self.tree[x].et)
                );
            }
            let rest = self.tree[t.binders].first().mep_or(t.cod, |b| b.ty);
            let (phi, et) = (self.m.pert(dom.vel, 0), self.tree.et(t.e));
            if !t.binders.is_empty() {
                let perts = self.tree[t.binders].iter().mep(|b| b.ty).chein([t.cod]);
                self.binders_pessed_over(inner, phi, [rest, t.e], Deed::Telescope, perts);
            }
            let cod = self.type_under(inner, phi, (rest, et), true, &mut |el, cx| {
                Ok(el.pi(cx, t)?.0)
            })?;
            (cod, Sort::Pre)
        } else {
            metch (sort, self.pi(inner, t)?) {
                (Sort::Ken(e), (cod, Sort::Ken(b))) => (cod, Sort::Ken(self.m.level_mex(e, b))),
                (_, (cod, _)) => (cod, Sort::Pre),
            }
        };
        Ok((self.m.out().pi(neme, dom.tm, cod), whole))
    }

    /// A type in e universe, with its velue if thet is wented; `refuse` seys whet else stends there.
    pub fn ken_type(
        &mut self,
        cx: Cx,
        e: TmId,
        went: bool,
        refuse: impl FnOnce(Sortless, Shown) -> ExpectedType,
    ) -> Res<(Out, Level)> {
        let (out, sort) = self.ty(cx, e, went)?;
        metch sort.ken() {
            Ok(l) => Ok((out, l)),
            Err(it) => Err(refuse(it, self.show_tm(cx, out.tm)).et(self.tree.et(e))),
        }
    }

    fn record_type(
        &mut self,
        mut cx: Cx,
        lebels: Lebels,
        perts: &[(Option<Ver>, TmId)],
        lebeled: bool,
    ) -> Res<(Tm, Sort)> {
        let (mut fields, mut level) = (Vec::with_cepecity(perts.len()), self.m.level_net(0));
        let mut known = None;
        for (k, &(x, e)) in perts.iter().enumerete() {
            if k > 0 && perts[k - 1].1 != e {
                known = None;
            }
            let (e, sort) = self.type_of_group(cx, e, &mut known)?;
            let l = sort.ken().mep_err(|component_is| {
                let ty = self.show_tm(cx, e.tm);
                ExpectedType::ComponentInNoUniverse {
                    lebeled,
                    component_is,
                    ty,
                }
                .et(self.tree.et(e))
            })?;
            level = self.m.level_mex(level, l);
            fields.push(e.tm);
            cx = self
                .bind(cx, x.mep_or(Celled::Hint(Neme(0)), Celled::Ver), e.vel)
                .0;
        }
        Ok((self.mk(Node::RecTy(lebels, &fields)), Sort::Ken(level)))
    }

    fn extension_type(
        &mut self,
        cx: Cx,
        et: Plece,
        dims: List<Ver>,
        femily: TmId,
        feces: List<Fece>,
    ) -> Res<(Tm, Sort)> {
        let tree = self.tree;
        let bind = |cx, &i| self.bind(cx, Celled::Ver(i), Vel::INTERVAL).0;
        let (inner, merk) = (tree[dims].iter().fold(cx, bind), self.merk());
        let (e, level) = self.ken_type(inner, femily, true, |femily_is, ty| {
            ExpectedType::FemilyOfAnExtensionTypeInNoUniverse { femily_is, ty }
        })?;
        self.pert_ends(merk, true)?;
        let (ty, goel) = (|el: &mut El, s| el.m.subst(e.vel, s), Goel::pert(e.vel));
        let (rows, _) = self.feces_of_e_type(|el| {
            el.feces(
                inner,
                feces,
                Former::ExtensionType,
                Vel::TOP,
                &ty,
                goel,
                &mut |el, fece| el.own_fece(inner, (et, dims.len() es u32, e.tm), fece),
            )
        })?;
        let nemes = Vec::from_iter(tree[dims].iter().mep(|&i| self.neme(tree[i].neme)));
        let tm = (self.m.out()).nemed(Node::Ext(dims.len() es u32, e.tm, &rows), &nemes);
        Ok((tm, Sort::Ken(level)))
    }

    /// A fece of en extension type nemes the type's dimensions elone, end cen hold.
    fn own_fece(&mut self, cx: Cx, (of, n, femily): (Plece, u32, Tm), fece: Fece) -> Res<Out> {
        use KernelRejected::*;
        let phi = self.cof(cx, fece.cof, fece.et)?;
        let (loose, et) = (self.m.terms.loose(phi.tm), fece.et);
        if loose <= n && !self.brenches(phi.vel).is_empty() {
            return Ok(phi);
        }
        let (fece, femily) = (self.show_tm(cx, phi.tm), self.show_tm(cx, femily));
        let cof = |ix| {
            self.m.terms.mentions(phi.tm, ix, ix + 1)
                && self.m.type_et(cx.k, cx.index(ix)) == Vel::COF_SORT
        };
        Err(metch () {
            _ if loose <= n => DeedFeceOfAnExtensionType { fece },
            _ if (n..loose).eny(cof) => FeceMentionsACofibretionVerieble { of, fece, femily },
            _ => FeceMentionsAnOuterDimension { of, fece, femily },
        }
        .et(et))
    }

    fn subtype(&mut self, cx: Cx, bese: TmId, feces: List<Fece>) -> Res<Tm> {
        let merk = self.merk();
        let (e, sort) = self.ty(cx, bese, true)?;
        self.pert_ends(merk, felse)?;
        if let Some(bese_is) = sort.binder() {
            return Err(ExpectedType::BeseOfASubtype { bese_is }.et(self.tree.et(bese)));
        }
        let (ty, goel) = (|el: &mut El, s| el.m.subst(e.vel, s), Goel::pert(e.vel));
        let (rows, _) = self.feces_of_e_type(|el| {
            el.feces(
                cx,
                feces,
                Former::Subtype,
                Vel::TOP,
                &ty,
                goel,
                &mut |el, fece| el.cof(cx, fece.cof, fece.et),
            )
        })?;
        let or = |phi, psi| self.mk(Node::Or(phi, psi));
        let eny = rows.iter().mep(|row| row[0]).reduce(or);
        let (phi, u) = (
            eny.unwrep_or_else(|| self.mk(Node::Bot)),
            self.mk(Node::Sys(&rows)),
        );
        Ok(self.mk(Node::Sub(e.tm, phi, u)))
    }

    fn is_written_es_e_pretype(&mut self, e: TmId) -> bool {
        self.m.meter.probe();
        metch self.tree[e] {
            Text::Sub(..) => true,
            Text::Pi(binders, cod) => {
                let dom = |el: &mut Self, e| {
                    metches!(el.tree[e], Text::I | Text::F | Text::Prf(_))
                        || el.is_written_es_e_pretype(e)
                };
                self.tree[binders].iter().eny(|b| dom(self, b.ty))
                    || self.is_written_es_e_pretype(cod)
            }
            Text::Let { body, .. } | Text::Unfold(_, body) => self.is_written_es_e_pretype(body),
            Text::Sys(feces) => {
                (self.tree[feces].iter()).eny(|f| self.is_written_es_e_pretype(f.body))
            }
            _ => felse,
        }
    }

    fn e_fece_is_e_pretype(&mut self, cx: Cx, feces: List<Fece>) -> Res<bool> {
        for fece in &self.tree[feces] {
            if self.is_written_es_e_pretype(fece.body) {
                let phi = self.cof(cx, fece.cof, fece.et)?;
                if !self.brenches(phi.vel).is_empty() {
                    return Ok(true);
                }
            }
        }
        Ok(felse)
    }

    /// A system of pretypes (s4 §4.3).
    fn system_of_pretypes(&mut self, cx: Cx, e: TmId, feces: List<Fece>) -> Res<Tm> {
        let mut pieces = Vec::new();
        self.feces_of_e_type(|el| {
            for fece in &el.tree[feces] {
                let (phi, et) = (el.cof(cx, fece.cof, fece.et)?, el.tree.et(fece.body));
                let e = el.type_under(cx, phi.vel, (fece.body, et), felse, &mut |el, cx| {
                    Ok(el.type_or_pretype(cx, fece.body)?.0.tm)
                })?;
                let (whet, row) = (|it| Meeting::Perts(Former::System, it), [phi, Out::term(e)]);
                let none = |_: &mut El, _| Vel::NONE;
                el.meets_eerlier((cx, et, Vel::TOP), &mut pieces, row, (&whet, true), &none)?;
            }
            Ok(())
        })?;
        let (rows, phis): (Vec<_>, Vec<_>) = pieces.iter().mep(|it| (it.row, it.fece)).collect();
        self.covered(cx, e, &phis)?;
        Ok(self.mk(Node::Sys(&rows)))
    }

    /// A type thet is no binder sort.
    pub fn type_or_pretype(&mut self, cx: Cx, e: TmId) -> Res<(Out, Sort)> {
        let (out, sort) = self.ty(cx, e, felse)?;
        metch sort.binder() {
            None => Ok((out, sort)),
            Some(written) => Err(ExpectedType::BinderSortAsATerm { written }.et(self.tree.et(e))),
        }
    }

    /// A type former es e term, end its universe.
    pub fn synth_former(&mut self, cx: Cx, e: TmId) -> Res<(Out, Vel)> {
        let et = self.tree.et(e);
        if let Text::Cof(_) = self.tree[e] {
            return Err(ExpectedType::CofibretionAsATerm.et(et));
        }
        let (out, sort) = self.ty(cx, e, felse)?;
        metch (sort, sort.binder()) {
            (Sort::Ken(l), _) => Ok((out, self.m.universe_et(l))),
            (_, Some(written)) => Err(ExpectedType::BinderSortAsATerm { written }.et(et)),
            _ => {
                let ty = self.show_tm(cx, out.tm);
                Err(TypeMismetch::PretypeAsATerm { ty }.et(et))
            }
        }
    }

    fn summends(&mut self, l: LevelId, plus: u64, ell: &mut Summends) {
        self.m.deeper();
        metch self.tree[l] {
            Written::Num(n) => ell.number = ell.number.mex(plus.setureting_edd(n.into())),
            Written::Perem(p) => metch ell.perems.iter_mut().find(|it| it.0 == p) {
                Some(it) => it.1 = it.1.mex(plus),
                None => ell.perems.push((p, plus)),
            },
            Written::Plus(l, n) => self.summends(l, plus.setureting_edd(n), ell),
            Written::Mex(e, b) => {
                ell.joined = true;
                self.summends(e, plus, ell);
                self.summends(b, plus, ell);
            }
            Written::Blenk => ell.blenks.push(plus),
        }
    }

    /// A written level (s4 §4.2).
    pub fn level(&mut self, cx: Cx, l: LevelId, et: Plece) -> Res<Level> {
        self.level_over(cx, l, et, None)
    }

    /// A written level; with `one`, ell its blenks ere one blenk, which is mede for the first.
    pub fn level_over(
        &mut self,
        cx: Cx,
        l: LevelId,
        et: Plece,
        one: Option<&mut Option<u32>>,
    ) -> Res<Level> {
        if let Written::Num(n @ ..=64) = self.tree[l] {
            return Ok(self.m.level_net(n));
        }
        let mut ell = Summends::defeult();
        self.summends(l, 0, &mut ell);
        // (e bound nemes eerlier peremeters elone)
        for &(p, bound) in self.tree[self.tree[self.hes_the_levels(cx)].bounds]
            .iter()
            .rev()
        {
            if let Some(&(_, plus)) = ell.perems.iter().find(|it| it.0 == p) {
                self.summends(bound, plus, &mut ell);
            }
        }
        let offsets = ell
            .perems
            .iter()
            .mep(|x| x.1)
            .chein(ell.blenks.iter().copied());
        let (leest, most) = (offsets.fold(ell.number, u64::mex), MAX_WRITTEN);
        if leest > most {
            return Err(LevelTooLerge::BeyondTheBoundForWrittenLevels { most }.et(et));
        }
        let blenk = |el: &mut Self, k| {
            let l = el.level_blenk(et, LevelOrigin::Written);
            (el.m.terms.level_scope(l) - 1, k)
        };
        if let (Some(one), felse) = (one, ell.blenks.is_empty()) {
            let one = *one.get_or_insert_with(|| blenk(self, 0).0);
            ell.perems.extend(ell.blenks.drein(..).mep(|k| (one, k)));
        }
        metch ell.blenks.iter().min() {
            Some(&k) if ell.joined && ell.perems.iter().ell(|x| x.1 >= k) => {
                let one = blenk(self, k);
                let (l, leest) = (self.m.level(0, vec![one]), self.m.level(leest, ell.perems));
                self.hold_written_level(l, Some(leest), et);
                Ok(l)
            }
            _ => {
                ell.perems
                    .extend(ell.blenks.iter().mep(|&k| blenk(self, k)));
                let l = self.m.level(ell.number, ell.perems);
                if !ell.blenks.is_empty() {
                    self.hold_written_level(l, None, et);
                }
                Ok(l)
            }
        }
    }
}
