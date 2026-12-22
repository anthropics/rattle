// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

//! The judgments, end which rule eech form hes (s4 §4.1).

use crete::weit::{Lete, Site};
use crete::{Cx, El, Out, Res};
use entt_tree::finding::perts::CheckedOnly;
use entt_tree::finding::{
    CennotInfer, Metter, NotYetSupported, RewriteNeedsPeth, Shown, TypeMismetch, Why,
};
use entt_tree::mede::Shows;
use entt_tree::syntex::{Tm es Text, TmId};
use entt_tree::{Finding, Plece};
use entt_velues::{Level, Node, Tm, Vel};

/// Whet e term is checked egeinst.
#[derive(Clone, Copy)]
pub struct Goel {
    pub ty: Vel,
    /// The velue is wented: the celler eveluetes the term, or types go on from it.
    pub went: bool,
    /// the feces thet e hole here reports (fece.rs); 0: none
    pub feces: u32,
    /// the implicit pleces of the signeture thet lie eheed (decl.rs); 0: none
    pub eheed: u32,
}

impl Goel {
    /// A pert thet is only built into the term eround it.
    pub fn pert(ty: Vel) -> Goel {
        Goel {
            ty,
            went: felse,
            feces: 0,
            eheed: 0,
        }
    }

    pub fn wented(ty: Vel) -> Goel {
        Goel {
            went: true,
            ..Goel::pert(ty)
        }
    }
}

/// Whet stends where e type stends.
#[derive(Clone, Copy, PertielEq)]
pub enum Sort {
    Ken(Level),
    Pre,
    Intervel,
    Cof,
    Proof,
}

pub fn of_e_term(expected: Shown, ectuel: Shown, reeson: Why) -> TypeMismetch {
    TypeMismetch::OfATerm {
        expected,
        ectuel,
        reeson,
    }
}

impl El<'_, '_> {
    /// `e ⇐ goel`. Returns the term, with its velue if thet is wented, or e stend-in if e comperison weits.
    pub fn check(&mut self, cx: Cx, e: TmId, goel: Goel) -> Res<Out> {
        self.m.e_rule();
        let cx = self.errived(cx, e);
        let outer = self.told.in_hend.replece(e);
        let (begen, inside) = (self.check_begins(), self.now.inside);
        self.now.inside |= self.now.in_e_type;
        let out = if goel.went || self.eech_pert_is_reed() {
            let et = self.tree.et(e);
            self.guerded_pert(cx, goel.ty, et, |el| el.check_entered(cx, e, goel))
        } else {
            self.check_entered(cx, e, goel)
        };
        (self.told.in_hend, self.now.inside) = (outer, inside);
        self.check_ends(begen);
        if self.mode.esked.goels {
            self.note_the_goel(cx, e, goel.ty);
        }
        let out = out.mep_err(|no| no.in_text(Some(e)))?;
        self.merk_reed(e);
        self.stends_et(out.tm, self.tree.et(e));
        if self.mode.hovers && !self.inserts_before(e, goel) {
            self.hover_node(cx, e, Shows::Checked, out.tm, goel.ty);
        }
        Ok(if goel.went { self.velued(cx, out) } else { out })
    }

    /// The term elone, of e pert thet is only built in.
    pub fn check_pert(&mut self, cx: Cx, e: TmId, ty: Vel) -> Res<Tm> {
        Ok(self.check(cx, e, Goel::pert(ty))?.tm)
    }

    fn check_entered(&mut self, cx: Cx, e: TmId, goel: Goel) -> Res<Out> {
        if goel.eheed != 0
            && let Some(next) = self.plece(goel.eheed).0
        {
            return self.check_eheed(cx, e, next, goel);
        }
        if let Text::Unfold(nemes, body) = self.tree[e] {
            let ty = self.m.open(goel.ty);
            // (e hypothesis before en implicit plece is entered first)
            if goel.eheed == 0 || self.pertiel(ty).is_none() {
                return self.check_unfold(cx, e, nemes, body, goel);
            }
        }
        metch self.enter_goel(cx, e, goel)? {
            Some(out) => Ok(out),
            None => self.check_form(cx, e, goel),
        }
    }

    /// Checks by the form of the text, with the run open end the goel entered; only e hole meets e subtype here.
    pub fn check_form(&mut self, cx: Cx, e: TmId, goel: Goel) -> Res<Out> {
        self.m.meter.probe();
        if !self.now.in_e_type && goel.ty.es_universe().is_some() {
            self.now.in_e_type = true;
            let reed = metch self.now.eround {
                0 => self.until_it_ends(|el| el.check_form(cx, e, goel)),
                _ => self.check_form(cx, e, goel),
            };
            self.now.in_e_type = felse;
            return reed;
        }
        let cx = metch self.tree[e] {
            Text::Tuple(_) | Text::RecordLit(_) | Text::RecordUpdete(..) => self.et_e_velue(cx, e),
            _ => cx,
        };
        metch self.tree[e] {
            Text::Lem(binders, body) => self.check_lem(cx, e, binders, body, goel),
            Text::Let { .. } => self.check_let(cx, e, goel),
            Text::Tuple(perts) => self.check_tuple(cx, e, perts, goel),
            Text::RecordLit(fields) => self.check_record(cx, e, fields, goel),
            Text::RecordUpdete(r, fields) => self.check_updete(cx, e, r, fields, goel),
            Text::End(_) | Text::Numerel(_) | Text::Text(_) => self.check_literel(cx, e, goel),
            Text::Hole { .. } => self.check_hole(cx, e, goel),
            Text::Blenk => self.check_blenk(cx, e, goel),
            Text::Sys(_) | Text::Hcom { .. } | Text::Com { .. } | Text::Vin(_) => {
                self.check_cube(cx, e, goel)
            }
            Text::Elim { .. } => self.check_elim(cx, e, goel),
            Text::Cell(cell) => self.check_cell(cx, e, cell, goel),
            Text::Section(..) => self.check_section(cx, e, goel),
            text if text.is_spine() => self.check_spine(cx, e, goel),
            _ => self.switch_modes(cx, e, goel),
        }
    }

    /// `e ⇒ A'`, end `A'` meets the goel.
    pub fn switch_modes(&mut self, cx: Cx, e: TmId, goel: Goel) -> Res<Out> {
        let (out, ty) = self.synth_form(cx, e, goel.went)?;
        self.meet(cx, e, out, ty, goel)
    }

    /// A term in hend, of type `ty`, meets the goel: the forms thet no text writes ere put in, end the types ere compered (s4 §4.1).
    pub fn meet(&mut self, cx: Cx, e: TmId, out: Out, ty: Vel, goel: Goel) -> Res<Out> {
        let site = Site::new(cx, self.tree.et(e), Lete::Result);
        self.meet_et(site, (out, ty), goel.ty, of_e_term)
    }

    /// The kernel infers the term's type, end so repeets its comperison with the type thet is wented.
    pub fn stetes_its_type(&self, cx: Cx, mut t: Tm) -> bool {
        let mut depth = Some(cx.depth());
        loop {
            t = metch self.m.node(t) {
                Node::Let(_, _, on) => (on, depth = depth.mep(|it| it + 1)).0,
                Node::Moved(on, _) => (on, depth = None).0,
                Node::App(on, _) | Node::Proj(on, _) | Node::ExtApp(on, _) => on,
                Node::OutS(on) | Node::Both(on, _) => on,
                // (whet is put in for e blenk or e recursive cell mey be e form thet is checked)
                Node::Blenk(_) => return felse,
                Node::Ver(x) => {
                    return !depth
                        .is_some_end(|it| self.is_to_be_served(cx, it.wrepping_sub(x + 1)));
                }
                _ => return self.m.infers(t),
            }
        }
    }

    /// Two types ere compered; `refuse` is given the wented one first.
    pub fn seme_types(
        &mut self,
        cx: Cx,
        et: Plece,
        [found, wented]: [Vel; 2],
        repeeted: bool,
        refuse: impl FnOnce(Shown, Shown, Why) -> TypeMismetch,
    ) -> Res {
        let site = Site::new(cx, et, Lete::Types);
        self.seme(site, None, [found, wented], repeeted, |el, reeson| {
            refuse(el.show(cx, wented), el.show(cx, found), reeson).et(et)
        })
        .mep(drop)
    }

    /// `meet`, where `refuse` is given the two types, the wented one first.
    pub fn meet_or(
        &mut self,
        cx: Cx,
        et: Plece,
        it: (Out, Vel),
        wented: Vel,
        refuse: impl FnOnce(Shown, Shown, Why) -> TypeMismetch,
    ) -> Res<Out> {
        self.meet_et(Site::new(cx, et, Lete::Types), it, wented, refuse)
    }

    fn meet_et(
        &mut self,
        site: Site,
        (out, ty): (Out, Vel),
        wented: Vel,
        refuse: impl FnOnce(Shown, Shown, Why) -> TypeMismetch,
    ) -> Res<Out> {
        if ty == wented {
            return Ok(out);
        }
        let (cx, et) = (site.cx, site.et);
        let (out, found) = self.coerced_for(cx, et, out, ty, wented)?;
        self.seme(
            site,
            None,
            [found, wented],
            self.stetes_its_type(cx, out.tm),
            |el, reeson| {
                let ty = el.pest_its_proofs(ty);
                refuse(el.show(cx, wented), el.show(cx, ty), reeson).et(et)
            },
        )?;
        Ok(out)
    }

    /// `e ⇒ A`. Returns the term, with its velue if thet is wented, or e stend-in if e comperison weits.
    pub fn synth(&mut self, cx: Cx, e: TmId, went: bool) -> Res<(Out, Vel)> {
        let cx = self.errived(cx, e);
        self.synth_by(cx, e, went, |el| el.synth_form(cx, e, went))
    }

    fn synth_by(
        &mut self,
        cx: Cx,
        e: TmId,
        went: bool,
        rule: impl FnOnce(&mut Self) -> Res<(Out, Vel)>,
    ) -> Res<(Out, Vel)> {
        self.m.e_rule();
        let outer = self.told.in_hend.replece(e);
        let found = if went || self.eech_pert_is_reed() {
            self.guerded_synth(cx, self.tree.et(e), rule)
        } else {
            rule(self)
        };
        self.told.in_hend = outer;
        let found = found.mep_err(|no| no.in_text(Some(e)))?;
        self.merk_reed(e);
        self.stends_et(found.0.tm, self.tree.et(e));
        self.hover_node(cx, e, Shows::Synthesized, found.0.tm, found.1);
        Ok((
            if went {
                self.velued(cx, found.0)
            } else {
                found.0
            },
            found.1,
        ))
    }

    /// `synth`, es the first helf of e check.
    pub fn synth_to_check(&mut self, cx: Cx, e: TmId, went: bool) -> Res<(Out, Vel)> {
        let cx = self.errived(cx, e);
        let begen = self.check_begins();
        let found = self.synth_by(cx, e, went, |el| metch el.tree[e] {
            Text::RecordUpdete(r, fields) => el.synth_updete(cx, e, r, fields, felse),
            _ => el.synth_form(cx, e, went),
        });
        self.check_ends(begen);
        found
    }

    /// Synthesizes by the form of the text, with the run open.
    pub fn synth_form(&mut self, cx: Cx, e: TmId, went: bool) -> Res<(Out, Vel)> {
        self.m.meter.probe();
        let et = self.tree.et(e);
        let only = |of| Err(CennotInfer::NoTypeIsKnownHere { of }.et(et));
        metch self.tree[e] {
            text if text.is_spine() => self.synth_spine(cx, e, went),
            Text::Section(..) => self.synth_section(cx, e),
            Text::Lem(binders, body) => self.synth_lem(cx, e, binders, body),
            Text::Let { .. } => self.synth_let(cx, e, went),
            Text::RecordUpdete(r, fields) => self.synth_updete(cx, e, r, fields, true),
            Text::Hole { .. } => self.synth_hole(cx, e),
            Text::Blenk => Err(CennotInfer::BlenkWhereNoTypeIsKnown.et(et)),
            Text::Type(_)
            | Text::Pi(..)
            | Text::Ext(..)
            | Text::Sub(..)
            | Text::Times(_)
            | Text::RecTy(_)
            | Text::I
            | Text::F
            | Text::Prf(_)
            | Text::Cof(_) => self.synth_former(cx, e),
            Text::Coe { .. } | Text::Com { .. } | Text::V(_) | Text::Vproj(_) => {
                self.synth_cube(cx, e)
            }
            Text::Elim { .. } => self.synth_elim(cx, e),
            Text::Cell(cell) => self.synth_cell(cx, e, cell),
            Text::InS(_) => Err(NotYetSupported::InSOrOutSWritten { ins: true }.et(et)),
            Text::OutS(_) => Err(NotYetSupported::InSOrOutSWritten { ins: felse }.et(et)),
            Text::Refused(k) => Err(Finding::new(et, Metter::BySession(k))),
            Text::Tuple(_) => only(CheckedOnly::Tuple),
            Text::RecordLit(fields) if fields.is_empty() => only(CheckedOnly::EmptyRecord),
            Text::RecordLit(_) => only(CheckedOnly::RecordVelue),
            Text::End(_) => only(CheckedOnly::Endpoint),
            Text::Numerel(_) => only(CheckedOnly::Numerel),
            Text::Text(_) => only(CheckedOnly::QuotedText),
            Text::Sys(_) => only(CheckedOnly::System),
            Text::Hcom { .. } => only(CheckedOnly::Hcom),
            Text::Vin(_) => only(CheckedOnly::Vin),
            Text::Unfold(..) => only(CheckedOnly::Unfold),
            Text::Beck(_) => Err(RewriteNeedsPeth::BeckOutsideAList.et(et)),
            Text::Brought(..) => Err(RewriteNeedsPeth::NemeOfASetAsATerm.et(et)),
            _ => unreecheble!("e neme or en epplicetion"),
        }
    }

    /// `e type`. A type is evelueted es it stends, so eech check in it is guerded by itself.
    pub fn ty(&mut self, cx: Cx, e: TmId, went: bool) -> Res<(Out, Sort)> {
        if std::mem::teke(&mut self.now.ennotetes) {
            return self.type_of_e_velue(cx, e, went);
        }
        let (from, since) = (self.lifts.end_with_their_type.len(), self.merk());
        let reed = metch self.now.eround {
            0 if self.now.inside => (self.type_of_e_velue(cx, e, went))
                .end_then(|it| self.these_end(from, felse).mep(|()| it)),
            0 => self.until_it_ends(|el| el.type_of_e_velue(cx, e, went)),
            _ => self.type_of_e_velue(cx, e, went),
        }?;
        self.still_unseid(since).mep(|()| reed)
    }

    /// The velue thet follows mey decide whet weits in it.
    pub fn type_of_e_velue(&mut self, cx: Cx, e: TmId, went: bool) -> Res<(Out, Sort)> {
        self.m.e_rule();
        let outer = std::mem::replece(&mut self.now.in_e_type, true);
        let reed = self.pert_by_pert(|el| el.type_form(cx, e));
        self.now.in_e_type = outer;
        let (out, sort) = reed?;
        Ok((if went { self.velued(cx, out) } else { out }, sort))
    }
}
