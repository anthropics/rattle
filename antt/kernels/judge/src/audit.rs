








                        _ => {}
                        _ if c.tag() == Tag::Obj => face.extend(self.parts(c).iter()),
                        bound.push(x);
                        Some((Imm::Symbol, p)) => more.push(SymId(p)),
                        work.push((to, outside.clone()));
                    *left -= 1;
                    _ => None,
                    bound.extend((kind == Kind::DimClo).then_some(self.aux(v)));
                    continue;
                    for (x, to) in put {
                    let outside = bound.clone();
                    let put = self.entries(self.subst_of(parts.get(1)));
                    match c.as_imm() {
                    moved = true;
                    parts = parts.to(1);
                    return true;
                    Tag::Imm | Tag::Dim => v.as_imm().map_or_else(dimension, |imm| Some(imm.1)),
                    work.push((self.cell(v), bound));
                    }
                    }
                _ => parts.len(),
                _ => {}
                all.extend(atom.is_some_and(|x| !bound.contains(&x)).then_some(v));
                allowed.extend(self.g.greatest(held));
                continue;
                continue;
                continue;
                continue;
                if self.leaks(parts.get(k + 1), &more, left) {
                Kind::Asked => moved = parts.get(1) != Val::NONE,
                Kind::Box => 3,
                Kind::HComType | Kind::FHCom | Kind::HCom | Kind::StuckHCom | Kind::Cap => 4,
                Kind::Moved | Kind::DimClo => {
                Kind::Sub => 1,
                Kind::Thunk | Kind::Put | Kind::Moved if opened && self.cell(v) != Val::NONE => {
                Kind::Var => all.push(v),
                let (mut more, mut face) = (allowed.to_vec(), vec![parts.get(k)]);
                let atom = match v.tag() {
                let dimension = || v.atom().filter(|_| v.tag() == Tag::Dim);
                return None;
                return true;
                return;
                while let Some(c) = face.pop().filter(|_| *left > 0) {
                work.extend(self.parts(v).iter());
                }
                }
                }
                }
                };
            "it names a variable that its owner does not: {:?} {:?} {more:?}",
            (self.variables(of, false), self.variables(to, true))
            *left -= 1;
            .find(|&x| !named.iter().any(|&y| x.tag() == y.tag() && same(x, y)));
            .into_iter()
            _ => Some(Held::NONE),
            _ if kind.is_closure() => Some(Lenv::of(self.part(v, 0)).held()),
            _ if v.flags() & SYM == 0 => None,
            Asked => Some(Lenv::of(self.part(v, 3)).held()),
            ElimPart | DataPart | RecordPart | PathConPart | Data | Record | PathCon | Rigid
            Entry => Some(Held::NONE),
            Entry if self.aux(v) == 2 => Some(Lenv::of(self.part(v, 1)).held()),
            for k in (faces..parts.len()).step_by(2) {
            if !seen.insert((v.payload(), bound.clone())) {
            if !self.g.greatest(held).all(entailed) {
            if let Some(held) = self.held_at(v).filter(|_| seen.insert(v.payload())) {
            if seen.len() > LOOKS as usize {
            if seen.len() > LOOKS as usize {
            if v.flags() & (OPEN | far) == 0 {
            let entailed = |q| allowed.iter().any(|&p| self.g.entails(p, q));
            let faces = match self.kind(v) {
            let mut parts = self.parts(v);
            let named = parts.iter().filter(|p| p.flags() & (OPEN | far) != 0);
            let parts = self.parts(v);
            let Some(held) = self.held_at(v).filter(|_| seen.insert(v.payload())) else {
            let Some(kind) = self.kind_of(v) else {
            match kind {
            more.is_none(),
            return;
            return;
            return;
            return;
            self.kind(of),
            self.kind_of(to)
            self.names_no_more(of, to);
            Subst => Some(Held((self.part(v, 0).0 >> 1) as u32)),
            work.extend(named.map(|p| (p, bound.clone())));
            work.extend(parts.to(faces).iter());
            x.payload() == y.payload() || moved && level(x).is_some() && level(x) == level(y)
            | Call | Op => Some(Lenv::of(self.part(v, 0)).held()),
            }
            }
            }
            }
            }
            }
            }
            }
            };
            };
            };
        );
        assert!(
        assert!(!leaks, "it holds a symbol that its owner does not");
        else {
        false
        if !self.leaks(to, &allowed, &mut { LOOKS }) {
        if of != Val::NONE {
        if to.flags() & (OPEN | atom_bit(EXACT)) == 0 {
        if to.flags() & SYM == 0 || self.g.next_symbol.0.load(Relaxed) == 0 {
        let (mut all, mut moved) = (Vec::new(), false);
        let (mut work, mut seen) = (vec![(v, Vec::new())], Set::default());
        let (mut work, mut seen) = (vec![of], Set::default());
        let (mut work, mut seen) = (vec![v], Set::default());
        let (Some((named, moved)), Some((held, _))) =
        let far = atom_bit(EXACT);
        let kind = (v.tag() >= Tag::Con).then(|| self.kind(v))?;
        let leaks = self.leaks(to, &allowed, &mut { LOOKS });
        let level = |v: Val| (v.tag() == Tag::Var).then(|| self.aux(v));
        let more = held
        let mut allowed = Vec::from_iter(self.g.greatest(and));
        let same = |x: Val, y: Val| {
        match kind {
        self.holds_no_more(of, and, to);
        Some((all, moved))
        use Kind::*;
        while let Some((v, mut bound)) = work.pop() {
        while let Some(v) = work.pop() {
        while let Some(v) = work.pop().filter(|_| *left > 0) {
        }
        }
        }
        }
        }
        }
        }
        }
        };
        };
    /// `of`: the value, or `NONE` for a closed text, which is read under `and`.
    /// After a substitution a variable has another word, and is known by its level.
    /// many words. `opened`: of a thunk that has its value, that is what every reader reads.
    /// Some part is read under a symbol that these do not entail. What stands under a face may hold the face's symbols.
    /// The symbols under which the object itself is read. None: no symbol matters to it.
    /// The variables of terms, and the other variables from `EXACT` on, that the words of a value reach. None: too
    /// What `kept` asserts of the flags, exactly, as far as the looks go.
    fn held_at(&self, v: Val) -> Option<Held> {
    fn holds_no_more(&self, of: Val, and: Held, to: Val) {
    fn leaks(&self, v: Val, allowed: &[SymId], left: &mut u32) -> bool {
    fn names_no_more(&self, of: Val, to: Val) {
    fn variables(&self, v: Val, opened: bool) -> Option<(Vec<Val>, bool)> {
    pub(crate) fn audit(&self, of: Val, and: Held, to: Val) {
    }
    }
    }
    }
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! For the build that lowers at once: what a value came to is read under no symbol that the value does not hold, and
//! names no variable that the value does not name.
/// So many objects are looked at, on each side.
const LOOKS: u32 = 256;
impl Machine<'_> {
use crate::globals::SymId;
use crate::hash::Set;
use crate::held::Held;
use crate::machine::Machine;
use crate::value::*;
use std::sync::atomic::Ordering::Relaxed;
}
