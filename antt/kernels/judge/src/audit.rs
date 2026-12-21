// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! For the build that lowers at once: what a value came to is read under no symbol that the value does not hold, and
//! names no variable that the value does not name.

use crate::globals::SymId;
use crate::hash::Set;
use crate::held::Held;
use crate::machine::Machine;
use crate::value::*;
use std::sync::atomic::Ordering::Relaxed;

/// So many objects are looked at, on each side.
const LOOKS: u32 = 256;

impl Machine<'_> {
    /// The symbols under which the object itself is read. None: no symbol matters to it.
    fn held_at(&self, v: Val) -> Option<Held> {
        use Kind::*;
        let kind = (v.tag() >= Tag::Con).then(|| self.kind(v))?;
        match kind {
            Subst => Some(Held((self.part(v, 0).0 >> 1) as u32)),
            Asked => Some(Lenv::of(self.part(v, 3)).held()),
            Entry if self.aux(v) == 2 => Some(Lenv::of(self.part(v, 1)).held()),
            Entry => Some(Held::NONE),
            _ if v.flags() & SYM == 0 => None,
            ElimPart | DataPart | RecordPart | PathConPart | Data | Record | PathCon | Rigid
            | Call | Op => Some(Lenv::of(self.part(v, 0)).held()),
            _ if kind.is_closure() => Some(Lenv::of(self.part(v, 0)).held()),
            _ => Some(Held::NONE),
        }
    }

    /// Some part is read under a symbol that these do not entail. What stands under a face may hold the face's symbols.
    fn leaks(&self, v: Val, allowed: &[SymId], left: &mut u32) -> bool {
        let (mut work, mut seen) = (vec![v], Set::default());
        while let Some(v) = work.pop().filter(|_| *left > 0) {
            let Some(held) = self.held_at(v).filter(|_| seen.insert(v.payload())) else {
                continue;
            };
            *left -= 1;
            let entailed = |q| allowed.iter().any(|&p| self.g.entails(p, q));
            if !self.g.greatest(held).all(entailed) {
                return true;
            }
            let parts = self.parts(v);
            let faces = match self.kind(v) {
                Kind::HComType | Kind::FHCom | Kind::HCom | Kind::StuckHCom | Kind::Cap => 4,
                Kind::Box => 3,
                Kind::Sub => 1,
                _ => parts.len(),
            };
            work.extend(parts.to(faces).iter());
            for k in (faces..parts.len()).step_by(2) {
                let (mut more, mut face) = (allowed.to_vec(), vec![parts.get(k)]);
                while let Some(c) = face.pop().filter(|_| *left > 0) {
                    *left -= 1;
                    match c.as_imm() {
                        Some((Imm::Symbol, p)) => more.push(SymId(p)),
                        _ if c.tag() == Tag::Obj => face.extend(self.parts(c).iter()),
                        _ => {}
                    }
                }
                if self.leaks(parts.get(k + 1), &more, left) {
                    return true;
                }
            }
        }
        false
    }

    /// The variables of terms, and the other variables from `EXACT` on, that the words of a value reach. None: too
    /// many words. `opened`: of a thunk that has its value, that is what every reader reads.
    fn variables(&self, v: Val, opened: bool) -> Option<(Vec<Val>, bool)> {
        let far = atom_bit(EXACT);
        let (mut work, mut seen) = (vec![(v, Vec::new())], Set::default());
        let (mut all, mut moved) = (Vec::new(), false);
        while let Some((v, mut bound)) = work.pop() {
            if v.flags() & (OPEN | far) == 0 {
                continue;
            }
            let Some(kind) = self.kind_of(v) else {
                let dimension = || v.atom().filter(|_| v.tag() == Tag::Dim);
                let atom = match v.tag() {
                    Tag::Imm | Tag::Dim => v.as_imm().map_or_else(dimension, |imm| Some(imm.1)),
                    _ => None,
                };
                all.extend(atom.is_some_and(|x| !bound.contains(&x)).then_some(v));
                continue;
