





















            "cons",
            "ls",
            bool_sort,
            bool_ty,
            both,
            bottom,
            cons,
            ff,
            fin,
            fs,
            fz,
            le,
            le,
            ls,
            lz,
            m,
            m.con_value(suc, vec![lm_value]),
            m.con_value(suc, vec![ln_value]),
            nat,
            nat_sort,
            nil,
            pair,
            suc,
            top,
            top_rec,
            tt,
            type0,
            vec![(cm, false), (cx, false), (cxs, false)],
            vec![(lm, false), (ln, false), (lp, false)],
            vec![suc_m, suc_n],
            vec![suc_m],
            vec,
            vec,
            zero,
        );
        );
        );
        declare_id(&mut m);
        let (cm, cm_value) = m.generic("m", nat);
        let (cx, _) = m.generic("x", va_value);
        let (cxs, _) = m.generic("xs", tail);
        let (fn_, _) = m.generic("n", nat);
        let (fst, _) = m.generic("fst", pa_value);
        let (i, _) = m.generic("i", fin_k);
        let (k, k_value) = m.generic("k", nat);
        let (k, k_value) = m.generic("k", nat);
        let (l1, _) = m.generic("m", nat);
        let (l2, _) = m.generic("n", nat);
        let (lm, lm_value) = m.generic("m", nat);
        let (ln, ln_value) = m.generic("n", nat);
        let (lp, _) = m.generic("p", le_mn);
        let (n, _) = m.generic("n", nat);
        let (n, n_value) = m.generic("n", nat);
        let (pa, pa_value) = m.generic("A", type0);
        let (pb, pb_value) = m.generic("B", type0);
        let (snd, _) = m.generic("snd", pb_value);
        let (suc_m, suc_n) = (
        let (va, va_value) = m.generic("A", type0);
        let (vn, _) = m.generic("n", nat);
        let bool_sort = m.declare_data("Bool", 0, vec![], vec![]);
        let bool_ty = m.data_value(bool_sort, vec![], vec![]);
        let both = m.declare_record("Both", 0, vec![pa, pb], vec![fst, snd]);
        let bottom = m.data_value(bottom_sort, vec![], vec![]);
        let bottom_sort = m.declare_data("⊥", 0, vec![], vec![]);
        let cons = m.declare_con(
        let ff = m.declare_con(bool_sort, "false", vec![], vec![]);
        let fin = m.declare_data("Fin", 0, vec![], vec![fn_]);
        let fin_k = m.data_value(fin, vec![], vec![k_value]);
        let fs = m.declare_con(fin, "fs", vec![(k, false), (i, false)], vec![suc_k]);
        let fz = m.declare_con(fin, "fz", vec![(k, false)], vec![suc_k]);
        let le = m.declare_data("Le", 0, vec![], vec![l1, l2]);
        let le_mn = m.data_value(le, vec![], vec![lm_value, ln_value]);
        let ls = m.declare_con(
        let lz = m.declare_con(le, "lz", vec![(n, false)], vec![zero_value, n_value]);
        let mut m = Model::new();
        let nat = m.data_value(nat_sort, vec![], vec![]);
        let nat_sort = m.declare_data("ℕ", 0, vec![], vec![]);
        let nil = m.declare_con(vec, "nil", vec![], vec![zero_value]);
        let pair = NO_DECLARATION;
        let suc = m.declare_con(nat_sort, "suc", vec![(n, false)], vec![]);
        let suc_k = m.con_value(suc, vec![k_value]);
        let suc_k = m.con_value(suc, vec![k_value]);
        let suc_m = m.con_value(suc, vec![cm_value]);
        let tail = m.data_value(vec, vec![va_value], vec![cm_value]);
        let top = m.record_value(top_rec, vec![]);
        let top_rec = m.declare_record("⊤", 0, vec![], vec![]);
        let tt = m.declare_con(bool_sort, "true", vec![], vec![]);
        let type0 = m.universe_value(0);
        let vec = m.declare_data("Vec", 0, vec![va], vec![vn]);
        let zero = m.declare_con(nat_sort, "zero", vec![], vec![]);
        let zero_value = m.con_value(zero, vec![]);
        Prelude {
        self.m.con_value(self.suc, vec![n])
        self.m.con_value(self.zero, vec![])
        self.m.data_value(self.vec, vec![a], vec![n])
        self.m.record_value(self.both, vec![a, b])
        self.m.sigma_value(vec![a, b])
        }
    /// `a × b`.
    /// `Both A B`, the declaration: a DECLARED record of two fields, with parameters A and B. It is nominal, and no tuple pattern is read at it (8.1).
    /// `Both a b`.
    /// `cons : (m : ℕ) (x : A) (xs : Vec A m) → Vec A (suc m)`.
    /// `false`.
    /// `Fin : ℕ → Type 0`.
    /// `fs : (k : ℕ) → Fin k → Fin (suc k)`.
    /// `fz : (k : ℕ) → Fin (suc k)`.
    /// `Le : ℕ → ℕ → Type 0`.
    /// `ls : (m n : ℕ) → Le m n → Le (suc m) (suc n)`.
    /// `lz : (n : ℕ) → Le zero n`.
    /// `nil : Vec A zero`.
    /// `suc : ℕ → ℕ`.
    /// `suc n`.
    /// `true`.
    /// `Type 0`.
    /// `Vec (A : Type 0) : ℕ → Type 0`.
    /// `Vec a n`.
    /// `zero`.
    /// `zero`.
    /// Bool, the declaration.
    /// Bool, the type.
    /// The model with the table.
    /// The model.
    /// Whose the fields of `A × B` are: nobody's. A × type is a record type with NO declaration, as the kernel's is to the elaborator ([`Model::sigma_value`]).
    /// ℕ, the declaration.
    /// ℕ, the type.
    /// ⊤, the declaration: a record with no field.
    /// ⊤, the type.
    /// ⊥, the type: a data type with no constructor.
    assert!(id == ID && refl == REFL);
    let (a, a_value) = m.generic("a", t_value);
    let (b, _) = m.generic("b", t_value);
    let (t, t_value) = m.generic("T", type0);
    let id = m.declare_data("Id", 0, vec![t, a], vec![b]);
    let refl = m.declare_con(id, "refl", vec![], vec![a_value]);
    let type0 = m.universe_value(0);
    pub bool_sort: SortId,
    pub bool_ty: Val,
    pub both: RecId,
    pub bottom: Val,
    pub cons: ConId,
    pub ff: ConId,
    pub fin: SortId,
    pub fn both_ty(&mut self, a: Val, b: Val) -> Val {
    pub fn new() -> Prelude {
    pub fn pair_ty(&mut self, a: Val, b: Val) -> Val {
    pub fn suc_value(&mut self, n: Val) -> Val {
    pub fn vec_ty(&mut self, a: Val, n: Val) -> Val {
    pub fn zero_value(&mut self) -> Val {
    pub fs: ConId,
    pub fz: ConId,
    pub le: SortId,
    pub ls: ConId,
    pub lz: ConId,
    pub m: Model,
    pub nat: Val,
    pub nat_sort: SortId,
    pub nil: ConId,
    pub pair: RecId,
    pub suc: ConId,
    pub top: Val,
    pub top_rec: RecId,
    pub tt: ConId,
    pub type0: Val,
    pub vec: SortId,
    pub zero: ConId,
    }
    }
    }
    }
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! [`Model::declare_data`], [`Model::declare_con`] and [`Model::declare_record`].
//! The model's table: Id, ℕ, Bool, ⊥, ⊤, ×, Both, Vec, Fin and Le. A test adds what else it needs by
/// `Id`: the first data type that [`Prelude::new`] declares. ps = (T, a), ē = (b) (2.2).
/// `refl`: the first constructor.
/// A model with the table declared, and the table's names.
/// Declares `Id` and `refl`, which must be a model's first data type and its first constructor.
impl Prelude {
pub const ID: SortId = SortId(0);
pub const REFL: ConId = ConId(0);
pub fn declare_id(m: &mut Model) {
pub struct Prelude {
use super::{ConId, Model, NO_DECLARATION, RecId, SortId, Val};
}
}
}
