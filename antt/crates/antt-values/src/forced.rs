// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The places at which two calls of one definition are equal if the calls are: where its body holds a parameter rigidly.

use crate::bitset::BitSet;
use crate::globals::DefId;
use crate::hash::Set;
use crate::held::Held;
use crate::kept::{WALKS, of_item};
use crate::level::FIRST_BLANK;
use crate::machine::Machine;
use crate::term::{self, Binder, Level, Levels, List, Node, Tm};
use crate::value::Val;

#[derive(Clone, Default)]
pub struct Forced {
    pub places: BitSet,
    /// those that the body holds applied, where they are first met
    pub applied: BitSet,
    /// over the definition's level parameters
    pub levels: Levels,
    /// the body shows its form, so that the call's type need not be looked at
    pub former: bool,
}

struct Walk {
    held: Held,
    params: u32,
    /// arguments beyond those that the body binds
    more: u32,
    places: BitSet,
    applied: BitSet,
    /// the parameters not yet in `places`, by index
    left: BitSet,
    /// the text goes to a place that is held applied
    handed: bool,
    levels: Vec<Level>,
    /// the level parameters that have not been found by themselves
    unmet: BitSet,
    seen: Set<(Tm, Under, bool)>,
}

impl Walk {
    /// A text under so many of the parameters is next.
    fn begins(&mut self, params: u32) {
        let left = |&x: &usize| !self.places.has(params as usize - 1 - x);
        (self.left, self.params) = ((0..params as usize).filter(left).collect(), params);
        self.seen.clear();
    }
}

/// The binders between the parameters and the place, and those of them that are no generic variables, the outermost first.
#[derive(Clone, Default, PartialEq, Eq, Hash)]
struct Under(u32, BitSet);

impl Under {
    /// `opaque`: an index under them all.
    fn more(&self, n: u32, opaque: Option<u32>) -> Under {
        let mut it = Under(self.0 + n, self.1.clone());
        if let Some(level) = opaque.and_then(|x| it.0.checked_sub(x + 1)) {
            it.1.add(level as usize);
        }
        it
    }

    fn generic(&self, x: u32) -> bool {
        x < self.0 && !self.1.has((self.0 - 1 - x) as usize)
    }
}

/// The question of `dropped_by`; below it, those of `forced_of`.
const DROPPED: u64 = u64::MAX;
/// Marks an answer whose sets are too wide for its words, and stand in a list.
const LISTED: u64 = 1 << 62;

impl<'h> Machine<'h> {
    /// Of a definition at so many arguments, where these symbols hold.
    pub fn forced_of(&mut self, d: DefId, held: Held, args: usize) -> Forced {
        let row = self.shaped(d, held);
        if row.op != 0 {
            return Forced::default();
        }
        let Some(body) = self.open_body(row, held) else {
            if self.lacks_its_body(d) {
                return Forced::default();
            }
            let (count, ty) = (self.levels_of(d), self.type_text(d));
            let levels = self.out().identity(count);
            return Forced {
                places: BitSet::first(args),
                applied: BitSet::NONE,
                levels,
                former: self.shows_read(ty),
            };
        };
        let (params, mut rest) = (self.terms.lams(body).0, body);
        // (short of a proof, the calls are compared under its face alone)
        for k in 0..params as usize * usize::from(args < params as usize) {
            match self.terms.node(rest) {
                Node::Lam(Binder::Proof(_), _) if k >= args => return Forced::default(),
                Node::Lam(_, body) => rest = body,
                _ => unreachable!(),
            }
        }
        self.walked(WALKS + (args as u64).saturating_sub(params.into()), d, held)
    }

    fn walked(&mut self, what: u64, d: DefId, held: Held) -> Forced {
        let key = [u64::from(d.0) << 31 | what & 0x7fff_ffff, held.0.into()].map(Val::nat);
        let known = self.conv.forced.get(key[0], key[1]).unwrap_or_else(|| {
            let find = |m: &mut Self, held| m.walk(what, d, held);
            let found = of_item(self, |m| m, (what, d, held), find).unwrap_or_default();
            let known = match what {
                DROPPED => Val::nat(found[0]),
                _ => self.mk_tuple(found.map(Val::nat)),
            };
            self.conv.forced.put(key[0], key[1], known);
            known
        });
        let [places, rest] = match what {
            DROPPED => [known.0 >> 1, 0],
            _ => [0, 1].map(|k| self.part(known, k).0 >> 1),
        };
        let [places, applied] = match places.checked_sub(LISTED) {
            None => [places, rest >> 33].map(BitSet::word),
            Some(list) => {
                let mut both = self.terms.list(List(list as u32)).split(|&k| k == u32::MAX);
                [0; 2].map(|_| {
                    both.next()
                        .into_iter()
                        .flatten()
                        .map(|&k| k as usize)
                        .collect()
                })
            }
        };
        Forced {
            places,
            applied,
            levels: Levels((rest >> 1) as u32),
            former: rest & 1 == 1,
        }
    }

    /// The answer to a question from `WALKS` on (kept.rs): the places; those that are held applied, the levels and `former`.
    pub(crate) fn walk(&mut self, what: u64, d: DefId, held: Held) -> [u64; 2] {
        let it = match what {
            DROPPED => self.dropped_anew(d, held),
            _ => self.forced_anew(d, held, (what - WALKS) as u32),
        };
        let rest = u64::from(it.levels.0) << 1 | u64::from(it.former);
        if let (Some(places @ ..LISTED), Some(applied @ ..0x4000_0000)) =
            (it.places.as_word(), it.applied.as_word())
        {
            return [places, applied << 33 | rest];
        }
        let both = (it.places.iter().chain([u32::MAX as usize])).chain(it.applied.iter());
        let both = self.out().list(&Vec::from_iter(both.map(|k| k as u32)));
        [LISTED + u64::from(both.0), rest]
    }

    fn forced_anew(&mut self, d: DefId, held: Held, more: u32) -> Forced {
        let row = self.def_row(d);
        let Some(body) = self.open_body(row, held) else {
            return Forced::default();
        };
        let (params, inner) = self.terms.lams(body);
        self.meter.probe();
        let mut walk = Walk {
            held,
            params,
            more,
            places: BitSet::NONE,
            applied: BitSet::NONE,
            left: BitSet::first(params as usize),
            handed: false,
            levels: Vec::new(),
            unmet: BitSet::first(self.levels_of(d) as usize),
            seen: Set::default(),
        };
        let former = self.rigid(&mut walk, inner, &Under::default(), true);
        let applied = walk.applied.clone();
        // equal arguments have equal types
        let (mut ty, mut doms) = (self.type_text(d), Vec::new());
        while let Node::Pi(dom, cod) = self.terms.node(ty) {
            doms.push((dom, cod));
            ty = cod;
        }
        // and equal calls too
        if let Some(&(_, end)) = doms.get(((params + more) as usize).wrapping_sub(1)) {
            walk.begins(params + more);
            self.rigid(&mut walk, end, &Under::default(), true);
        }
        for (k, &(dom, _)) in doms.iter().enumerate().rev() {
            if walk.places.has(k) {
                walk.begins(k as u32);
                self.rigid(&mut walk, dom, &Under::default(), true);
            }
        }
        Forced {
            places: walk.places,
            applied,
            levels: self.levels(&walk.levels),
            former,
        }
    }

    /// The level parameters that stand by themselves among these levels.
    pub fn lone_parameters(&self, ls: Levels) -> BitSet {
        let lone = (self.terms.levels(ls).iter()).filter_map(|&l| self.terms.atom(l));
        (lone.filter(|it| it.0 < FIRST_BLANK))
            .map(|it| it.0 as usize)
            .collect()
    }

    /// For each of the first `n` domains of a written function type, the earlier places on which it may rest: those that it names,
    /// and those on which they rest. All, where the text does not show that domain. They go behind what the list holds.
