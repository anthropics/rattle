






























                        .map(move |more| [one.clone(), more.clone()].concat())
                        let (r, s) = (dim(self, i), dim(self, j));
                        let (r, s) = (dim(self, i), self.put(Node::Dim(end)));
                        None => self.face_of_a_variable(phi),
                        self.face_eq(r, s)
                        self.face_eq(r, s)
                        Some(_) => panic!("a cofibration is put for a cofibration variable"),
                        Some(Node::Cof(to)) => to,
                        Some(Node::Var(psi)) => self.face_of_a_variable(psi),
                    Atom::End(i, end) => {
                    Atom::Holds(phi) => match at(self, phi) {
                    Atom::Same(i, j) => {
                    None => m.put(Node::Var(x)),
                    Some(node) => m.put(node),
                    std::cmp::Ordering::Equal => {}
                    std::cmp::Ordering::Greater => same.push((j, i)),
                    std::cmp::Ordering::Less => same.push((i, j)),
                    with.iter()
                    }
                    }
                    },
                .collect();
                .collect::<Vec<_>>()
                .filter_map(Model::conjunction)
                .find(|(y, _)| *y == x)
                .flat_map(|one| {
                .into_iter()
                .join(" ∨ "),
                .map(|(_, to)| m.node(*to).clone())
                .map(|d| format!("({})", d.iter().map(atom).collect::<Vec<_>>().join(" ∧ ")))
                .map(|from| Atom::Same(stands_for(&same, from), from)),
                Atom::End(i, _) | Atom::Holds(i) => vec![i],
                Atom::End(i, end) => (i, self.put(Node::Dim(end))),
                Atom::End(i, end) => out.push(Atom::End(stands_for(&same, i), end)),
                Atom::Holds(phi) => (phi, self.put(Node::Cof(top))),
                Atom::Holds(phi) => out.push(atom_holds(phi)),
                Atom::Same(..) => {}
                Atom::Same(i, j) => (j, self.put(Node::Var(i))),
                Atom::Same(i, j) => vec![i, j],
                let (i, j) = (stands_for(&same, i), stands_for(&same, j));
                let dim = |m: &mut Model, x: VarId| match at(m, x) {
                match i.0.cmp(&j.0) {
                parts.push(match atom {
                x = *to;
                }
                })
                });
                };
            (Dim::End(_), Dim::End(_)) => return self.face_bottom(),
            (Dim::End(a), Dim::End(b)) if a == b => return self.face_top(),
            (Dim::Var(i), Dim::End(end)) | (Dim::End(end), Dim::Var(i)) => Atom::End(i, end),
            (Dim::Var(i), Dim::Var(j)) => Atom::Same(i.min_by_key(j), i.max_by_key(j)),
            (Dim::Var(i), Dim::Var(j)) if i == j => return self.face_top(),
            .any(|a| matches!(*a, Atom::End(i, true) if out.contains(&Atom::End(i, false))));
            .collect()
            .collect()
            .collect();
            .flat_map(|atom| match *atom {
            .flat_map(|f| self.disjuncts(*f).clone())
            .iter()
            .iter()
            .iter()
            .map(|atom| match *atom {
            // each atom becomes a face; the disjunct is their conjunction
            [] => "0 = 1".to_owned(),
            [one] => one.iter().map(atom).collect::<Vec<_>>().join(" ∧ "),
            [one] if one.is_empty() => "0 = 0".to_owned(),
            _ => panic!("a dimension is 0, 1 or a variable"),
            all = (all.iter())
            Atom::End(i, end) => format!("{} = {}", name(i), u8::from(end)),
            Atom::Holds(phi) => name(phi),
            Atom::Same(i, j) => format!("{} = {}", name(i), name(j)),
            disjuncts = vec![Vec::new()];
            for atom in disjunct {
            if let Atom::Same(i, j) = *atom {
            later
            let (x, to) = self.restricted[k];
            let map = self.as_a_substitution(disjunct);
            let mut parts = Vec::new();
            let under = self.face_under(psi, &map);
            let with = self.disjuncts(*face).clone();
            many => (many.iter())
            map.iter()
            match atom {
            Node::Dim(end) => Dim::End(end),
            Node::Var(x) => Dim::Var(x),
            out.push(self.face_and(&parts));
            return face;
            return Ok(v);
            self.face_is_top(under)
            self.restricted[k] = (x, self.subst(to, &more)?);
            while let Some((to, _)) = same.iter().find(|(_, from)| *from == x) {
            x
            }
            }
            }
            }
            })
            })
        &self.faces[face.0 as usize]
        (!clash).then_some(out)
        (self.disjuncts(face).iter().flatten())
        );
        // each later variable is told once, against the one that stands for it in the end
        // which variable stands for each: a variable that was made earlier stands for a later one
        disjunct
        disjuncts.dedup();
        disjuncts.sort();
        Face((self.faces.len() - 1) as u32)
        for atom in &todo {
        for atom in todo {
        for disjunct in self.disjuncts(face).clone() {
        for face in faces {
        for k in 0..self.restricted.len() {
        if disjuncts.iter().any(Vec::is_empty) {
        if map.is_empty() {
        if self.0 <= other.0 { other } else { self }
        if self.0 <= other.0 { self } else { other }
        if self.restricted.is_empty() {
        let (mut todo, mut same, mut out) = (atoms, Vec::new(), Vec::new());
        let all = faces
        let at = |m: &Model, x: VarId| {
        let atom = match (self.dim_of(r), self.dim_of(s)) {
        let atom = |a: &Atom| match *a {
        let clash = out
        let disjuncts = self.disjuncts(face);
        let later: Vec<VarId> = same.iter().map(|(_, from)| *from).collect();
        let map = self.restricted.clone();
        let map = self.restricted.clone();
        let mut all: Disjuncts = vec![Vec::new()];
        let mut out = Vec::new();
        let stands_for = |same: &[(VarId, VarId)], mut x: VarId| {
        let top = self.face_top();
        match *self.node(r) {
        match disjuncts.as_slice() {
        Ok(())
        out.dedup();
        out.extend(
        out.sort();
        self.disjuncts(face).is_empty()
        self.disjuncts(face).iter().any(Vec::is_empty)
        self.disjuncts(phi).clone().iter().all(|disjunct| {
        self.entails(phi, psi) && self.entails(psi, phi)
        self.face_or(&out)
        self.face_under(face, &map)
        self.faces.push(disjuncts);
        self.put_face(all)
        self.put_face(all)
        self.put_face(vec![vec![Atom::Holds(phi)]])
        self.put_face(vec![vec![atom]])
        self.put_face(vec![Vec::new()])
        self.put_face(Vec::new())
        self.restricted.extend(more);
        self.show_face_by(face, &|x| self.shown_name(x))
        self.subst(v, &map)
        todo.sort();
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        })
        };
        };
        };
        };
    /// `i = 0` (false) or `i = 1` (true).
    /// `i = j`, the variable that was made first standing first.
    /// `r = s`, of two dimensions.
    /// `φ ∧ ψ ∧ …`.
    /// `φ ∨ ψ ∨ …`.
    /// A face as antt writes it.
    /// A face as it is under the faces that are assumed.
    /// A face under a substitution, simplified.
    /// A value as it is under the faces that are assumed.
    /// Adds to the restriction, and puts what is added through what stood: so that the whole is one
    /// One disjunct as a substitution: what [`crate::sem::Sem::assume`] adds to the restriction.
    /// One disjunct, simplified: `None` if it cannot hold. The equations between variables are put through the
    /// rest, so that `i = j ∧ i = 0 ∧ j = 1` is seen to be false.
    /// substitution, applied once.
    /// The same, with each variable named by `name`.
    /// The variables that a face names.
    /// Whether it holds nowhere: it IS ⊥.
    /// Whether the face holds wherever it is asked: it IS ⊤.
    /// Whether two faces are one: each entails the other.
    /// Whether φ entails ψ: under each disjunct of φ, ψ is ⊤.
    /// φ, a cofibration variable.
    /// φ.
    /// ⊤.
    /// ⊥.
    Atom::Holds(phi)
    End(bool),
    End(VarId, bool),
    fn conjunction(atoms: Vec<Atom>) -> Option<Vec<Atom>> {
    fn dim_of(&self, r: Val) -> Dim {
    fn entails(&mut self, phi: Face, psi: Face) -> bool {
    fn max_by_key(self, other: VarId) -> VarId {
    fn min_by_key(self, other: VarId) -> VarId {
    fn put_face(&mut self, mut disjuncts: Disjuncts) -> Face {
    Holds(VarId),
    pub fn face_and(&mut self, faces: &[Face]) -> Face {
    pub fn face_bottom(&mut self) -> Face {
    pub fn face_eq(&mut self, r: Val, s: Val) -> Face {
    pub fn face_is_bottom(&self, face: Face) -> bool {
    pub fn face_is_top(&self, face: Face) -> bool {
    pub fn face_of_a_variable(&mut self, phi: VarId) -> Face {
    pub fn face_or(&mut self, faces: &[Face]) -> Face {
    pub fn face_top(&mut self) -> Face {
    pub(super) fn as_a_substitution(&mut self, disjunct: &[Atom]) -> Vec<(VarId, Val)> {
    pub(super) fn disjuncts(&self, face: Face) -> &Disjuncts {
    pub(super) fn face_names(&self, face: Face) -> Vec<VarId> {
    pub(super) fn face_under(&mut self, face: Face, map: &[(VarId, Val)]) -> Face {
    pub(super) fn faces_are_one(&mut self, phi: Face, psi: Face) -> bool {
    pub(super) fn forced(&mut self, v: Val) -> Ask<Val> {
    pub(super) fn forced_face(&mut self, face: Face) -> Face {
    pub(super) fn restrict(&mut self, more: Vec<(VarId, Val)>) -> Ask<()> {
    pub(super) fn show_face(&self, face: Face) -> String {
    pub(super) fn show_face_by(&self, face: Face, name: &dyn Fn(VarId) -> String) -> String {
    Same(VarId, VarId),
    Var(VarId),
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
#[derive(Clone, Copy, PartialEq, Eq)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//! **A dimension** is 0, 1 or a variable at 𝕀. **A face** is a cofibration in disjunctive normal form: a list
//! **A restriction** of the context ([`crate::sem::Sem::assume`]) is a SUBSTITUTION: `i = 0` puts 0 for i, `i = j`
//! Dimensions and faces of the model (section 14's Notation; 2.4's judgment on two dimensions; 2.6a).
//! disjunct that cannot hold is dropped, and one that holds emptily makes the whole ⊤.
//! is handed ([`Model::forced`]). There is no Kan operation here: no `coe`, no `hcom`, no `V`.
//! normalizes again; so "under the face" is: every judgment first puts the restriction through what it
//! of disjuncts, each a list of atoms `i = 0`, `i = 1`, `i = j` or φ, a cofibration VARIABLE, which can only be
//! of Γ or a binder's own. ⊤ is the one empty disjunct, ⊥ no disjunct. Every face that is made is simplified: a
//! puts one variable for the other, φ puts ⊤ for φ. The model's values are normal forms, and substitution
/// A dimension, as a face's atoms are made of it.
/// A face's disjuncts.
/// A face: a position in the model's table of faces.
/// An atom of a face.
enum Dim {
fn atom_holds(phi: VarId) -> Atom {
impl Model {
impl VarId {
pub struct Face(pub(super) u32);
pub(super) enum Atom {
pub(super) type Disjuncts = Vec<Vec<Atom>>;
use crate::sem::Ask;
use super::{Model, Node, Val, VarId};
}
}
}
}
}
