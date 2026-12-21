// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Dimensions and faces of the model (section 14's Notation; 2.4's judgment on two dimensions; 2.6a).
//!
//! **A dimension** is 0, 1 or a variable at 𝕀. **A face** is a cofibration in disjunctive normal form: a list
//! of disjuncts, each a list of atoms `i = 0`, `i = 1`, `i = j` or φ, a cofibration VARIABLE, which can only be
//! of Γ or a binder's own. ⊤ is the one empty disjunct, ⊥ no disjunct. Every face that is made is simplified: a
//! disjunct that cannot hold is dropped, and one that holds emptily makes the whole ⊤.
//!
//! **A restriction** of the context ([`crate::sem::Sem::assume`]) is a SUBSTITUTION: `i = 0` puts 0 for i, `i = j`
//! puts one variable for the other, φ puts ⊤ for φ. The model's values are normal forms, and substitution
//! normalizes again; so "under the face" is: every judgment first puts the restriction through what it
//! is handed ([`Model::forced`]). There is no Kan operation here: no `coe`, no `hcom`, no `V`.

use super::{Model, Node, Val, VarId};
use crate::sem::Ask;

/// A face: a position in the model's table of faces.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Face(pub(super) u32);

/// An atom of a face.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub(super) enum Atom {
    /// `i = 0` (false) or `i = 1` (true).
    End(VarId, bool),
    /// `i = j`, the variable that was made first standing first.
    Same(VarId, VarId),
    /// φ.
    Holds(VarId),
}

/// A face's disjuncts.
pub(super) type Disjuncts = Vec<Vec<Atom>>;

/// A dimension, as a face's atoms are made of it.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Dim {
    End(bool),
    Var(VarId),
}

impl Model {
    pub(super) fn disjuncts(&self, face: Face) -> &Disjuncts {
        &self.faces[face.0 as usize]
    }

    fn put_face(&mut self, mut disjuncts: Disjuncts) -> Face {
        if disjuncts.iter().any(Vec::is_empty) {
            disjuncts = vec![Vec::new()];
        }
        disjuncts.sort();
        disjuncts.dedup();
        self.faces.push(disjuncts);
        Face((self.faces.len() - 1) as u32)
    }

    fn dim_of(&self, r: Val) -> Dim {
        match *self.node(r) {
            Node::Dim(end) => Dim::End(end),
            Node::Var(x) => Dim::Var(x),
            _ => panic!("a dimension is 0, 1 or a variable"),
        }
    }

    /// One disjunct, simplified: `None` if it cannot hold. The equations between variables are put through the
    /// rest, so that `i = j ∧ i = 0 ∧ j = 1` is seen to be false.
    fn conjunction(atoms: Vec<Atom>) -> Option<Vec<Atom>> {
        let (mut todo, mut same, mut out) = (atoms, Vec::new(), Vec::new());
        // which variable stands for each: a variable that was made earlier stands for a later one
        let stands_for = |same: &[(VarId, VarId)], mut x: VarId| {
            while let Some((to, _)) = same.iter().find(|(_, from)| *from == x) {
                x = *to;
            }
            x
        };
        todo.sort();
        for atom in &todo {
            if let Atom::Same(i, j) = *atom {
                let (i, j) = (stands_for(&same, i), stands_for(&same, j));
                match i.0.cmp(&j.0) {
                    std::cmp::Ordering::Less => same.push((i, j)),
                    std::cmp::Ordering::Greater => same.push((j, i)),
                    std::cmp::Ordering::Equal => {}
                }
            }
        }
        for atom in todo {
            match atom {
                Atom::End(i, end) => out.push(Atom::End(stands_for(&same, i), end)),
                Atom::Holds(phi) => out.push(atom_holds(phi)),
                Atom::Same(..) => {}
            }
        }
        // each later variable is told once, against the one that stands for it in the end
        let later: Vec<VarId> = same.iter().map(|(_, from)| *from).collect();
        out.extend(
            later
                .into_iter()
                .map(|from| Atom::Same(stands_for(&same, from), from)),
        );
        out.sort();
        out.dedup();
        let clash = out
            .iter()
            .any(|a| matches!(*a, Atom::End(i, true) if out.contains(&Atom::End(i, false))));
        (!clash).then_some(out)
    }

    /// ⊤.
    pub fn face_top(&mut self) -> Face {
        self.put_face(vec![Vec::new()])
    }

    /// ⊥.
    pub fn face_bottom(&mut self) -> Face {
        self.put_face(Vec::new())
    }

    /// `r = s`, of two dimensions.
    pub fn face_eq(&mut self, r: Val, s: Val) -> Face {
        let atom = match (self.dim_of(r), self.dim_of(s)) {
            (Dim::End(a), Dim::End(b)) if a == b => return self.face_top(),
            (Dim::End(_), Dim::End(_)) => return self.face_bottom(),
            (Dim::Var(i), Dim::End(end)) | (Dim::End(end), Dim::Var(i)) => Atom::End(i, end),
            (Dim::Var(i), Dim::Var(j)) if i == j => return self.face_top(),
            (Dim::Var(i), Dim::Var(j)) => Atom::Same(i.min_by_key(j), i.max_by_key(j)),
        };
        self.put_face(vec![vec![atom]])
    }

    /// φ, a cofibration variable.
    pub fn face_of_a_variable(&mut self, phi: VarId) -> Face {
        self.put_face(vec![vec![Atom::Holds(phi)]])
    }

    /// `φ ∨ ψ ∨ …`.
    pub fn face_or(&mut self, faces: &[Face]) -> Face {
        let all = faces
            .iter()
            .flat_map(|f| self.disjuncts(*f).clone())
            .collect();
        self.put_face(all)
    }

    /// `φ ∧ ψ ∧ …`.
    pub fn face_and(&mut self, faces: &[Face]) -> Face {
        let mut all: Disjuncts = vec![Vec::new()];
        for face in faces {
            let with = self.disjuncts(*face).clone();
            all = (all.iter())
                .flat_map(|one| {
                    with.iter()
                        .map(move |more| [one.clone(), more.clone()].concat())
                })
                .filter_map(Model::conjunction)
