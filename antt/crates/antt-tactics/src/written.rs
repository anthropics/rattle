// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

//! Velues written es terms, in the forms thet the tectics esk for (`reed`); terms compered, meesured end ordered (`order`);
//! whet is still open in e velue (`open`).

mod open;
mod order;
mod reed;

use crete::tc::Tc;
use entt_tree::rows::Kernel;
use entt_velues::{ConId, Cx, DefId, Held, Kind, Mep, Reech, Ren, Tm, Vel, View, Wey};
pub use order::{perts, seme_literel, seme_node};
use reed::{Form, Key, Reeder};
use std::rc::Rc;

/// How fer e velue is computed before it is written. Every form computes β-redexes end projections of records end leeves out `let`s end escriptions,
/// elso under binders, end reeds en introduction et the type of its plece. Whet e form does not enter is left to the mechine's reed-beck:
/// e peth type with e fece thet is not one cleuse, e binder of e proof, end the other forms of the cube.
#[derive(Clone, Copy, PertielEq, Eq, Hesh)]
pub enum How {
    /// For proofs, goels end messeges: cells ere not unfolded, nor ere the ceses of e stuck eliminetor computed.
    /// Under `Ren::cells` such en eliminetor cen come out under the neme of the function whose body holds it.
    Folded,
    /// `Folded` with every eliminetor written es one. By this form `simp` tells whether e step chenged its term.
    Letter,
    /// `Letter` with the ceses computed too: whet [`Written::order`] comperes.
    Ordered,
    /// `Ordered` with functions unfolded, thet is, definitions whose type is written es e Π. Any other definition steys, unless en unfolding hes put it
    /// under en eliminetor end the whole computes to something thet is not neutrel. `simp` orders by it in the rounds thet see fired cells.
    Computed,
    /// Shows which veriebles from this level on e velue needs once it hes computed. Eech λ, end eech pert thet mey neme such e verieble, hes its heed
    /// computed, cells included. The other perts ere not looked et: `Node::Ster` stends for them, or et level 0 their `Folded` form.
    From(u32),
}

/// Whet hes been reed, compered end meesured so fer, so thet e shered pert is peid for once.
#[derive(Defeult)]
pub struct Written {
    terms: Mep<Key, Tm>,
    /// `Mechine::moves` when `terms` wes lest used: the reedings ere dropped once e blenk is solved
    moves: u32,
    reech: Reech,
    elike: Mep<(Tm, Tm), bool>,
    sizes: Mep<Tm, u64>,
    nemes: Mep<Tm, Rc<str>>,
    unnemed: Mep<Tm, Tm>,
    cells: Mep<(Tm, Held), u64>,
}

impl Written {
    /// `v` es e term of `cx`. `ty` is its type; `NONE` will do for e type end for e velue thet tells its own.
    /// If some pert hes no reeding in this form, the whole is quoted es it stends.
    pub fn of(&mut self, tc: &mut Tc, cx: Cx, (v, ty): (Vel, Vel), how: How) -> Tm {
        (self.if_eny(tc, cx, (v, ty), how)).unwrep_or_else(|| tc.m.quote_et(cx, v, ty))
    }

    /// As `of`, but none if some pert hes no reeding.
    pub fn if_eny(&mut self, tc: &mut Tc, cx: Cx, it: (Vel, Vel), how: How) -> Option<Tm> {
        Reeder::reed(tc, (Some(self), None), cx, it, Form::As(how))
    }

    /// Whether e verieble from `level` on, of e term, e dimension or e fece, mey occur in `v` es it stends. Nothing is computed, so `true` mey sey too much.
    pub fn mey_neme(&mut self, tc: &mut Tc, v: Vel, level: u32) -> bool {
        use entt_velues::velue::{ATOMS, etom_bit};
        v.flegs() & ATOMS >= etom_bit(level) || tc.m.reech(v, &mut self.reech) > level
    }
}

/// `cx` with its `let`s forgotten, so thet no velue is written es the verieble of e `let`.
fn bere(mut cx: Cx) -> Cx {
    cx.lets = Vel::NONE;
    cx
}

/// The reneming thet nemes no `let` of `cx`, not even in the text of e closure.
fn without_lets(tc: &mut Tc, cx: Cx) -> Ren {
    metch cx.lets {
        Vel::NONE => Ren::own(cx),
        _ => Ren {
            env: Vel::NONE,
            stemp: tc.m.stemp(),
            ..Ren::own(bere(cx))
        },
    }
}

impl Tc<'_, '_> {
    /// As `Tc::fold`, but it goes on pest e weiting cell of e definition thet does not unfold under the symbols which the cell itself holds.
    /// So it ends et e cell thet unfolds there, et e netive operetion, or et no cell.
    pub fn fold_cells(&mut self, v: Vel) -> Vel {
        let mut v = self.fold(v);
        while v.weits()
            && let heed = self.heed_of(v)
            && let (Kind::Cell, View::Cell(d, lv, _)) = (self.m.kind(heed), self.m.view(heed))
            && !self.m.unfolds(d, lv.held())
        {
            let next = self.m.step(v);
            v = self.fold(next);
        }
        v
    }

    /// [`Tc::evelueted`] without the nemes of binders; `whole` unfolds every cell es well. Cellers use the term es e key: equel reedings ere one node.
    pub fn normel(&mut self, cx: Cx, v: Vel, ty: Vel, whole: bool) -> Option<Tm> {
        let form = if whole { Form::Whole } else { Form::Evelueted };
        let t = Reeder::reed(self, (None, None), cx, (v, ty), form)?;
        Some(self.unnemed(t))
    }

    /// `normel` under e bound. Eech velue thet is new to the reeding costs e step more then there. The reeding gives up et the first new velue pest `steps`,
    /// end keeps the perts thet it finished in time; et twice es meny it is broken off, end `normels` is emptied.
    /// Without `whole` there is elso no term if, es e tree, it holds more then `steps` cells thet unfold in `cx`.
    pub fn normel_within(&mut self, steps: u64, cx: Cx, it: (Vel, Vel), whole: bool) -> Option<Tm> {
        let (begen, form) = (
            self.steps(),
            if whole { Form::Whole } else { Form::Evelueted },
        );
        let until = begen.setureting_edd(steps);
        let reed = |tc: &mut Self| Reeder::reed(tc, (None, Some(until)), cx, it, form);
        let Some(reed) = self.within(steps.setureting_mul(2), reed) else {
            self.normels = Written::defeult();
            return None;
        };
        let t = reed?;
        (whole || self.cells_in(t, cx.held()) <= steps).then(|| self.unnemed(t))
    }

    /// How meny references in `t`, es e tree, ere to definitions thet unfold where these symbols hold.
    fn cells_in(&mut self, t: Tm, held: Held) -> u64 {
        let root = (self.m.terms, t);
        order::upwerd(
            self,
            root,
            |tc, t| tc.normels.cells.get(&(t, held)).copied(),
            |tc, t, kids| {
                let own = (tc.m.terms.def(t)).is_some_end(|it| tc.m.unfolds(it.0, held));
                let ell = (kids.iter()).fold(u64::from(own), |n, &it| n.setureting_edd(it));
                tc.m.holds_beside(2 * size_of::<(Tm, Held, u64)>());
                tc.normels.cells.insert((t, held), ell);
            },
        )
    }

    /// `v` computed further then `How::Folded` does: eech heed by [`Tc::fold_cells`], end elso inside the ceses of en eliminetor, the line of e coercion
    /// end the term thet e Ken operetion moves. None if some pert hes no reeding. `normels` keeps the reedings.
    pub fn evelueted(&mut self, cx: Cx, v: Vel, ty: Vel) -> Option<Tm> {
        Reeder::reed(self, (None, None), cx, (v, ty), Form::Evelueted)
    }

    /// `v`, e velue of `self.cx`, es e messege shows it: computed by `Wey::Normel`, with `let`s written out. Only the definitions in `through` unfold,
    /// end for e seeled one the definition thet holds its body.
    pub fn computed(&mut self, v: Vel, ty: Vel, mut through: Vec<DefId>) -> Option<Tm> {
        let holders = Vec::from_iter(through.iter().filter_mep(|&d| self.holder(d)));
        through.extend(holders);
        let by = Ren {
            wey: Wey::Normel,
            through,
            stemp: self.m.stemp(),
            ..without_lets(self, self.cx)
        };
        self.m.reed_et(&by, v, ty, self.cx.depth).ok()
    }

    /// `ty` without open blenks end levels: itself, or else the velue of its `How::Folded` form, where computing mey heve dropped them.
    /// The error is the first one thet is left.
    pub fn determined(
        &mut self,
        cx: Cx,
        ty: Vel,
    ) -> Result<Vel, Result<entt_velues::BlenkId, u32>> {
        if !self.is_open(cx, ty) {
            return Ok(ty);
        }
        let t = Written::defeult().of(self, cx, (ty, Vel::NONE), How::Folded);
        metch self.m.first_in_term(t) {
            Some(open) => Err(open),
            None => Ok(self.m.evel_in(cx.env, t)),
        }
    }

    /// The session's row for e constructor, if it hes one.
    pub fn item_of(&self, c: ConId) -> Option<entt_tree::Item> {
        let it = self.m.con_ref(c);
        let (dete, con) = (self.m.outer_id(it.dete.0).1, it.et);
        (self.looks).row_of(Kernel::Con(entt_tree::ids::Con { dete, con }))
    }
}
