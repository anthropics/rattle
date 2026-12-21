// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The model's table: Id, ℕ, Bool, ⊥, ⊤, ×, Both, Vec, Fin and Le. A test adds what else it needs by
//! [`Model::declare_data`], [`Model::declare_con`] and [`Model::declare_record`].

use super::{ConId, Model, NO_DECLARATION, RecId, SortId, Val};

/// `Id`: the first data type that [`Prelude::new`] declares. ps = (T, a), ē = (b) (2.2).
pub const ID: SortId = SortId(0);
/// `refl`: the first constructor.
pub const REFL: ConId = ConId(0);

/// Declares `Id` and `refl`, which must be a model's first data type and its first constructor.
pub fn declare_id(m: &mut Model) {
    let type0 = m.universe_value(0);
    let (t, t_value) = m.generic("T", type0);
    let (a, a_value) = m.generic("a", t_value);
    let (b, _) = m.generic("b", t_value);
    let id = m.declare_data("Id", 0, vec![t, a], vec![b]);
    let refl = m.declare_con(id, "refl", vec![], vec![a_value]);
    assert!(id == ID && refl == REFL);
}

/// A model with the table declared, and the table's names.
pub struct Prelude {
    /// The model.
    pub m: Model,
    /// `Type 0`.
    pub type0: Val,
    /// ℕ, the declaration.
    pub nat_sort: SortId,
    /// ℕ, the type.
    pub nat: Val,
    /// `zero`.
    pub zero: ConId,
    /// `suc : ℕ → ℕ`.
    pub suc: ConId,
    /// Bool, the declaration.
    pub bool_sort: SortId,
    /// Bool, the type.
    pub bool_ty: Val,
    /// `true`.
    pub tt: ConId,
    /// `false`.
    pub ff: ConId,
    /// ⊥, the type: a data type with no constructor.
    pub bottom: Val,
    /// ⊤, the declaration: a record with no field.
    pub top_rec: RecId,
    /// ⊤, the type.
    pub top: Val,
    /// Whose the fields of `A × B` are: nobody's. A × type is a record type with NO declaration, as the kernel's is to the elaborator ([`Model::sigma_value`]).
    pub pair: RecId,
    /// `Both A B`, the declaration: a DECLARED record of two fields, with parameters A and B. It is nominal, and no tuple pattern is read at it (8.1).
    pub both: RecId,
    /// `Vec (A : Type 0) : ℕ → Type 0`.
    pub vec: SortId,
    /// `nil : Vec A zero`.
    pub nil: ConId,
    /// `cons : (m : ℕ) (x : A) (xs : Vec A m) → Vec A (suc m)`.
    pub cons: ConId,
    /// `Fin : ℕ → Type 0`.
    pub fin: SortId,
    /// `fz : (k : ℕ) → Fin (suc k)`.
    pub fz: ConId,
    /// `fs : (k : ℕ) → Fin k → Fin (suc k)`.
    pub fs: ConId,
    /// `Le : ℕ → ℕ → Type 0`.
    pub le: SortId,
    /// `lz : (n : ℕ) → Le zero n`.
    pub lz: ConId,
    /// `ls : (m n : ℕ) → Le m n → Le (suc m) (suc n)`.
    pub ls: ConId,
}

impl Prelude {
    /// The model with the table.
    pub fn new() -> Prelude {
        let mut m = Model::new();
        let type0 = m.universe_value(0);

        declare_id(&mut m);

        let nat_sort = m.declare_data("ℕ", 0, vec![], vec![]);
        let nat = m.data_value(nat_sort, vec![], vec![]);
        let zero = m.declare_con(nat_sort, "zero", vec![], vec![]);
        let (n, _) = m.generic("n", nat);
        let suc = m.declare_con(nat_sort, "suc", vec![(n, false)], vec![]);

        let bool_sort = m.declare_data("Bool", 0, vec![], vec![]);
        let bool_ty = m.data_value(bool_sort, vec![], vec![]);
        let tt = m.declare_con(bool_sort, "true", vec![], vec![]);
        let ff = m.declare_con(bool_sort, "false", vec![], vec![]);

        let bottom_sort = m.declare_data("⊥", 0, vec![], vec![]);
        let bottom = m.data_value(bottom_sort, vec![], vec![]);

        let top_rec = m.declare_record("⊤", 0, vec![], vec![]);
        let top = m.record_value(top_rec, vec![]);

        let (pa, pa_value) = m.generic("A", type0);
        let (pb, pb_value) = m.generic("B", type0);
        let (fst, _) = m.generic("fst", pa_value);
        let (snd, _) = m.generic("snd", pb_value);
