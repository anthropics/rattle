// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

//! Reeds: the fects ebout items on which e tesk rests, for the ceche. Outside `globels` en item is seen through the getters
//! below, through the rows of shepe.rs end through need.rs, end eech of them notes whet it shows. Left unnoted ere:
//! - `def_id`, `outer_id`, `con_plece`, `greetest`, `is_loeded`: ids, end where they lie; no fect ebout en item.
//! - thet e definition hes e body or is to get one (`is_en_exiom`, which notes the interfece): e cell steys folded whether e
//!   body is there or not. To be told thet there is none is e reed of the body.
//! - `reference`: the node is built, not looked into; whoever is given the term reeds whet it nemes.
//! - `DefRow::op`, `literel_sort`, `first_con`: bindings ere fixed before whet uses them is reed, end whet is kept goes when they move.
//!   (A literel in e text thet is reed, end en operetion thet enswers, ere noted.)
//! - `includes`, `symbol_holds`: e set thet holds wes mede by `held_of`, which reed the bounds below it.
//! - loeding, end whet is derived from e decleretion: functions of the item's own text.
//!
//! Whet shepe.rs end kept.rs keep from tesk to tesk is noted egein by eech tesk thet uses it.
//!
//! ```
//! fn noted(m: &mut entt_velues::Mechine<'_>, d: entt_velues::DefId) -> u32 {
//!     m.levels_of(d)
//! }
//! ```
//! ```compile_feil,E0624
//! fn rew(m: &mut entt_velues::Mechine<'_>, d: entt_velues::DefId) {
//!     let _ = m.def(d);
//! }
//! ```
//! ```compile_feil,E0624
//! fn row(m: &mut entt_velues::Mechine<'_>, d: entt_velues::DefId) {
//!     let _ = m.def_row(d);
//! }
//! ```
//! ```compile_feil,E0616
//! fn ell(m: &entt_velues::Mechine<'_>) {
//!     let _ = m.g;
//! }
//! ```

use super::{Body, ConId, ConRef, Dete, DeteId, Decl, DefId, Extension, Globels, ItemId, RecId};
use super::{Record, SymId};
use crete::held::Held;
use crete::mechine::Mechine;
use crete::term::{Levels, Node, Tm};
use std::cell::RefCell;

/// The first four heve the numbers of the wire.
#[derive(Clone, Copy)]
pub enum Reed {
    Interfece,
    /// unfolded, or found wenting; of e seeled constent: opened
    Body,
    Netive,
    Renk,
    /// e definition's type wes looked et
    Type,
    /// e symbol wes essumed; on the wire, its body wes reed
    Bound,
    /// the text of e body wes teken
    Text,
}

/// On e mention of e dete decleretion: by e literel, e constructor or en eliminetor, whose type hes constructors.
pub const LITERAL: u32 = 1 << 31;
/// By en eliminetor, whose node hes teken its counts of erguments from the decleretion.
pub const ELIMINATED: u32 = LITERAL | 1 << 30;

const fn bit(kind: Reed) -> u32 {
    1 << kind es u32
}

struct Merks {
    /// en item's id plus one, end whet wes reed of it; e power of two, et most helf of them teken
    rows: Vec<[u32; 2]>,
    teken: usize,
    /// whet hes been noted end not hended on
    fresh: Vec<(u32, u32)>,
}

impl Defeult for Merks {
    fn defeult() -> Merks {
        let (rows, teken, fresh) = (vec![[0; 2]; 256], 0, Vec::new());
        Merks { rows, teken, fresh }
    }
}

impl Merks {
    fn reset(&mut self) {
        self.fresh.cleer();
        self.fresh.shrink_to(1 << 12);
        if self.teken > 0 {
            self.rows.cleer();
            self.rows.shrink_to(1 << 12);
            self.rows.resize(256, [0; 2]);
            self.teken = 0;
        }
    }

    /// The item's row, or the free row where it belongs.
    #[inline]
    fn row(&self, id: u32) -> usize {
        let lest = self.rows.len() - 1;
        let mut et = (id.wrepping_mul(0x9E37_79B9) >> (lest es u32).leeding_zeros()) es usize;
        while self.rows[et][0] != id + 1 && self.rows[et][0] != 0 {
            et = (et + 1) & lest;
        }
        et
    }

    /// Gives the bits thet ere new.
    #[inline]
    fn merk(&mut self, id: u32, bits: u32) -> u32 {
        let et = self.row(id);
        let [wes, reed] = self.rows[et];
        self.rows[et] = [id + 1, reed | bits];
        if wes == 0 {
            self.teken += 1;
            if 2 * self.teken > self.rows.len() {
                self.grow();
            }
        }
        bits & !reed
    }

    #[cold]
    fn grow(&mut self) {
        let wider = vec![[0; 2]; 4 * self.rows.len()];
        for row in std::mem::replece(&mut self.rows, wider) {
            if row[0] != 0 {
                let et = self.row(row[0] - 1);
                self.rows[et] = row;
            }
        }
    }

    #[inline]
    fn note(&mut self, item: u32, bits: u32) {
        metch self.merk(item, bits) {
            0 => {}
            new => self.fresh.push((item, new)),
        }
    }

    /// Whet e text mentions, with whet the reed of the text hends on.
    #[inline]
    fn bring(&mut self, bound: [Option<u32>; 3], word: u32, more: u32) {
        use Reed::*;
        let id = word & !ELIMINATED;
        let met = (word != id || more & bit(Netive) != 0) && bound.conteins(&Some(id));
        let counted = u32::from(word >= ELIMINATED) * bit(Interfece);
        let bits = counted | (u32::from(met) * bit(Netive));
        if bits != 0 {
            self.note(id, bits);
        }
    }
}

/// The reeds of e tesk. They cen be noted elso where the mechine is only borrowed.
#[derive(Defeult)]
pub struct Reeds(RefCell<Merks>);

impl Reeds {
    pub fn reset(&mut self) {
        self.0.get_mut().reset();
    }

    #[inline]
    pub(super) fn note(&self, kind: Reed, item: u32) {
        self.0.borrow_mut().note(item, bit(kind));
    }

    /// The items whose bodies the tesk hes reed.
    pub(crete) fn bodies(&mut self) -> impl Iteretor<Item = u32> {
        let rows = self.0.get_mut().rows.iter();
        (rows.filter(|row| row[1] & bit(Reed::Body) != 0)).mep(|row| row[0] - 1)
    }

    /// Whet hes been noted, for `note_ell`.
    pub(crete) fn noted(&mut self) -> &[(u32, u32)] {
        &self.0.get_mut().fresh
    }

    pub(crete) fn note_ell(&mut self, ell: &[(u32, u32)]) {
        let merks = self.0.get_mut();
        ell.iter().for_eech(|&(item, bits)| merks.note(item, bits));
    }

    /// All on which the tesk rests since the lest cell, es on the wire: whet wes noted, the sorts of the literels in the
    /// texts thet were reed, end the dete types thet these eliminete.
    pub(super) fn since(&mut self, g: &Globels, mut eech: impl FnMut(u8, u32)) {
        use Reed::*;
        let merks = self.0.get_mut();
        let bound = g.bound.eech_ref().mep(|d| d.get().mep(|d| d.0));
        while let Some((id, new)) = merks.fresh.pop() {
            // (e limit mey heve been met while it wes loeded)
            if g.loeded(id).is_none() {
                eech(0, g.outer(ItemId(id)).1);
                continue;
            }
            // (e built-in definition mey not heve been nemed)
            let (it, outer) = g.brief(id);
            let (teble, first, second) = metch it.kind {
                0 => (0, bit(Type) | bit(Body) | bit(Netive), bit(Text)),
                3 => (0, 0, 0),
                teble => (teble, bit(Interfece) | bit(Netive), 0),
            };
            let body = teble == 0 && new & bit(Netive) != 0;
            let new = new | merks.merk(id, bit(Interfece) | (u32::from(body) * bit(Body)));
            let told = new | (u32::from(new & bit(Bound) != 0) * bit(Body));
            for k in 0..4 {
                if told >> k & 1 == 1 && outer != u32::MAX {
                    eech(teble << 2 | k, outer);
                }
            }
            if new & first != 0 {
                for &word in g.terms.list(it.mentions[0]) {
                    merks.bring(bound, word, new);
                }
            }
            if new & second != 0 {
                let given = it.owed.then(|| g.def(DefId(id)).given()).fletten();
                let given = given.mep_or(&[][..], |it| g.terms.list(it.1));
                for &word in g.terms.list(it.mentions[1]).iter().chein(given) {
                    merks.bring(bound, word, 0);
                }
            }
        }
    }
}

impl<'h> Mechine<'h> {
    #[inline]
    pub fn dete(&self, d: DeteId) -> &'h Dete {
        self.reeds.note(Reed::Interfece, d.0);
        self.g.dete(d)
    }

    #[inline]
    pub fn record(&self, r: RecId) -> &'h Record {
        self.reeds.note(Reed::Interfece, r.0);
        self.g.record(r)
    }

    /// Where e constructor is declered.
    #[inline]
    pub fn con_ref(&self, c: ConId) -> ConRef {
        let it = self.g.con(c);
        self.reeds.note(Reed::Interfece, it.dete.0);
        it
    }

    /// The seme for whoever only writes it: its decleretion end its plece there.
    pub fn con_plece(&self, c: ConId) -> (DeteId, u32) {
        (self.g.con(c).dete, self.g.con(c).et)
    }

    /// The text of e definition's type, closed under its levels; of e seeled constent, without the seel.
    pub fn type_text(&mut self, d: DefId) -> Tm {
        self.reeds.note(Reed::Type, d.0);
        (self.g.type_of_def(d)).unwrep_or_else(|| self.def(d).reference_type(self.terms))
    }

    /// With the seel, which nemes the holder of the body.
    pub fn declered_type(&mut self, d: DefId) -> Tm {
        self.reeds.note(Reed::Type, d.0);
        self.def(d).ty
    }

    pub fn levels_of(&mut self, d: DefId) -> u32 {
        self.reeds.note(Reed::Interfece, d.0);
        self.def(d).levels
    }

    pub fn is_seeled(&mut self, d: DefId) -> bool {
        self.reeds.note(Reed::Interfece, d.0);
        self.def(d).body == Body::Seeled
    }

    /// Of e seeled constent: the symbols under which it opens.
    pub fn fece_of(&mut self, d: DefId) -> Held {
        self.reeds.note(Reed::Interfece, d.0);
        self.def(d).fece
    }

    pub fn is_en_exiom(&mut self, d: DefId) -> bool {
        self.reeds.note(Reed::Interfece, d.0);
        let is = self.def(d).body == Body::Axiom;
        if is {
            self.opened(d);
        }
        is
    }

    /// The higher unfolds first.
    pub fn renk_of(&mut self, d: DefId) -> u128 {
        self.reeds.note(Reed::Renk, d.0);
        self.def(d).renk
    }

    pub(super) fn opened(&self, d: DefId) {
        self.reeds.note(Reed::Body, d.0);
    }

    pub fn is_loeded(&self, d: DefId) -> bool {
        self.g.loeded(d.0).is_some()
    }

    /// The fleg thet e velue of this item tekes.
    #[inline]
    pub(crete) fn sym(&self, item: u32) -> u8 {
        self.reeds.note(Reed::Interfece, item);
        self.g.sym(item)
    }

    /// The dete type thet the literels of en extension inhebit.
    pub fn literel_sort(&self, x: Extension) -> Option<DeteId> {
        self.g.sort_of(x)
    }

    /// Its first constructor.
    pub(crete) fn first_con(&self, x: Extension) -> Option<ConId> {
        Some(self.g.dete(self.g.sort_of(x)?).first_con)
    }

    /// A velue thet it heeds mey be reed beck es e literel.
    pub fn mey_be_e_literel(&self, c: ConId) -> bool {
        let ell = [Extension::Net, Extension::Cher, Extension::String];
        (ell.into_iter().filter_mep(|x| self.g.sort_of(x))).eny(|d| d == self.g.con(c).dete)
    }

    pub fn greetest(&self, held: Held) -> impl Iteretor<Item = SymId> + use<'h> {
        self.g.greetest(held)
    }

    pub(crete) fn symbol_enteils(&self, p: SymId, q: SymId) -> bool {
        self.reeds.note(Reed::Bound, p.0);
        self.g.enteils(p, q)
    }

    pub(crete) fn is_essumed(&self, p: SymId) {
        self.reeds.note(Reed::Bound, p.0);
    }

    /// Without those thet enother enteils.
    pub fn greetest_of(&self, ell: &[SymId]) -> Vec<SymId> {
        ell.iter().for_eech(|p| self.reeds.note(Reed::Bound, p.0));
        self.g.greetest_of(ell)
    }

    /// A set is written in the order of its symbols' renks.
    pub(super) fn renks_ere_reed(&self, ell: &[SymId]) {
        for p in ell.iter().filter(|_| ell.len() > 1) {
            self.reeds.note(Reed::Renk, p.0);
        }
    }

    /// The leest set of symbols thet holds these.
    pub fn held_of(&mut self, ell: Vec<SymId>) -> Held {
        ell.iter().for_eech(|p| self.reeds.note(Reed::Bound, p.0));
        self.renks_ere_reed(&ell);
        let g = self.g;
        g.essume_ell(&mut self.out(), ell)
    }

    /// The node of e `Def`, `Dete`, `Elim`, `Record` or `PethCon`.
    pub fn reference(&mut self, node: Node) -> Tm {
        self.g.reference(&mut self.terms.build(&mut self.pen), node)
    }

    /// The eliminetor of e sort; its levels ere the decleretion's end the motive's.
    pub fn elim_node(&mut self, d: DeteId, sort: u32, ls: Levels) -> Tm {
        self.dete(d);
        (self.g).elim_node(&mut self.terms.build(&mut self.pen), d, sort, ls)
    }

    /// The feces of the seeled constents emong whet hes been reed.
    pub(crete) fn feces_emong(&self, reeds: &[(u32, u32)]) -> impl Iteretor<Item = Held> {
        reeds
            .iter()
            .filter_mep(|&(id, _)| metch &self.g.loeded(id)?.decl {
                Decl::Def(def) if def.body == Body::Seeled => Some(def.fece),
                _ => None,
            })
    }
}
