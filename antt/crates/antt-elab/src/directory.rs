// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The directory of the admitted data declarations that the compiler of matches reads, and the borrowed form of it
//! that answers its questions. They stand in a file of their own so that the compiler
//! cannot reach past the questions: [`TableData`] notes a look for each answer, and its fields, like
//! [`DataDir`]'s, are private to this file.

use crate::ast::{GlobalId, ImplicitBinder};
use crate::elab::{KernelRef, Table};
use crate::hash::Map;
use crate::scope::GlobalKind;

/// How a constructor field recurs into the signature being eliminated.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Recursion {
    /// not a recursive field
    None,
    /// a sort of the signature (any sort of it, for a mutual signature): the eliminator's
    /// method binds a hypothesis right after the field
    Direct,
    /// `(z̄ : B̄) → X …`: the hypothesis is a function of the same `arity`
    Infinitary { arity: u32 },
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct FieldInfo {
    /// the field's name as declared, if the constructor's type names it (for case skeletons
    /// and goal displays; binding is positional)
    pub name: Option<String>,
    /// the field's binder, if it is implicit
    pub implicit: Option<ImplicitBinder>,
    pub recursive: Recursion,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct ConInfo {
    /// the constructor's entry in the elaborator's table
    pub global: GlobalId,
    /// without the named blocks around
    pub name: String,
    pub fields: Vec<FieldInfo>,
    /// dimension parameters after the fields: non-zero for a path constructor, whose case is a
    /// cube over them with the boundary's faces prescribed (an `elim` case binds them after the
    /// fields; clauses over such a sort are refused)
    pub dims: u32,
    /// a path constructor whose declared boundary mentions one of its own RECURSIVE fields
    /// (`dp y i [i = 0 ↦ ds y]`, `squash x y i [i = 0 ↦ x | …]`): read through the eliminator,
    /// such a face is the sibling case applied at that field's induction hypothesis — or, for a
    /// bare field, the hypothesis itself — so the case's cube type names hypotheses; false for a point
    /// constructor and for faces over external fields or earlier constructors only (`loop`,
    /// `merid a i`, a quotient's `eq a b r i [i = 0 ↦ cls a | …]`)
    pub faces_name_hyp: bool,
    /// some face of the declared boundary IS one of the constructor's own recursive fields, bare
    /// (`dp x i [ i = 1 ↦ x ]`): beneath SOLVED index equations (matches §7.9) no case for it can be admitted
    pub face_is_rec_field: bool,
}

impl ConInfo {
    /// Whether its name alone is a pattern: it has no explicit field and no dimension.
    pub(crate) fn is_bare(&self) -> bool {
        self.dims == 0 && self.fields.iter().all(|f| f.implicit.is_some())
    }
}

/// The constructors of data sorts, by the scope checker's identities. The session implements it
/// from its table of admitted declarations.
pub trait DataInfo {
    /// The constructors of a sort in declaration order — the order of an eliminator's methods.
    fn constructors(&self, sort: GlobalId) -> &[ConInfo];
}

/// The directory of the admitted data declarations, keyed by [`GlobalId`]. It
/// is part of the session's [`Table`] and covers the first `covered()` rows in the order they were
/// FILLED; [`Table::index_data`] extends it, and says when the session calls it. An entry depends
/// only on its own row (a sort's or constructor's row is never written after it is filled) and
/// the kernel's declaration, never on when it is made.
#[derive(Default, PartialEq)]
pub struct DataDir {
    cons: Map<GlobalId, Vec<ConInfo>>,
    con_sort: Map<GlobalId, GlobalId>,
    sig_size: Map<GlobalId, usize>,
    names: Map<GlobalId, String>,
    /// the table's global for each kernel sort, for reading a value's head back
    by_sort: Map<antt_terms::syntax::SortRef, GlobalId>,
    conref: Map<GlobalId, antt_terms::syntax::ConRef>,
    /// the inverse of `conref`
    by_conref: Map<antt_terms::syntax::ConRef, GlobalId>,
    covered: usize,
}

/// Without the two tables keyed by the kernel's references, which have no order to print them
/// in. `by_conref` is the inverse of `conref`; two directories that differ in `by_sort` alone print
/// alike.
impl std::fmt::Debug for DataDir {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("DataDir")
            .field("cons", &self.cons)
            .field("con_sort", &self.con_sort)
            .field("sig_size", &self.sig_size)
            .field("names", &self.names)
            .field("conref", &self.conref)
            .field("covered", &self.covered)
            .finish_non_exhaustive()
    }
}

impl DataDir {
    /// How many of the table's filled rows the directory covers, in the order they were filled.
    pub(crate) fn covered(&self) -> usize {
        self.covered
    }

    /// Extend the directory to the end of `filled`: the ids of the table's filled rows in the order
    /// they were filled, from the first on. `rows`: the table's cells, by id.
    pub(crate) fn catch_up(
        &mut self,
        (first, rows): (u32, &[crate::elab::RowCell]),
        filled: &[GlobalId],
        globals: &antt_terms::Globals,
    ) {
        assert!(
            self.covered <= filled.len(),
            "internal error in the compiler of matches: the table has fewer rows than its directory of data declarations covers; this is a bug in antt, not in the file being checked: please report this"
        );
        let from = self.covered;
        // the sorts that gained a constructor: their lists are put back in the kernel's order
        let mut touched: Vec<GlobalId> = Vec::new();
        for &gid in &filled[from..] {
            let g = rows[(gid.0 - first) as usize].get().unwrap_or_else(|| {
                panic!("internal error in the compiler of matches: row {} of the table is on the list of filled rows and is empty; this is a bug in antt, not in the file being checked: please report this", gid.0)
            });
            if let (GlobalKind::Con { sort }, KernelRef::Con(_)) = (&g.kind, g.kernel) {
                touched.push(*sort);
            }
            match (&g.kind, g.kernel) {
                (GlobalKind::Sort, KernelRef::Sort(s)) => {
                    self.names.insert(gid, g.name.clone());
                    self.by_sort.insert(s, gid);
                    self.cons.entry(gid).or_default();
                    #[expect(clippy::disallowed_methods, reason = "the directory of every data type. It is filled on no one group's behalf; TableData notes a look for each answer, and the hash of a sort's or a constructor's row holds its declaration's hash (which covers the fields' names, as the names of bound variables)")]
                    let d = globals
                        .data(s.data)
                        .expect("internal error in the compiler of matches: a table row names a data declaration the kernel does not hold; this is a bug in antt: please report this");
                    self.sig_size.insert(gid, d.sorts.len());
                }
                (GlobalKind::Con { sort }, KernelRef::Con(c)) => {
                    self.con_sort.insert(gid, *sort);
                    self.conref.insert(gid, c);
                    let first = *self.by_conref.entry(c).or_insert(gid);
                    debug_assert_eq!(first, gid, "one table row per kernel constructor");
                    #[expect(clippy::disallowed_methods, reason = "as on the arm for a sort, above")]
                    let d = globals.data(c.data).expect("internal error in the compiler of matches: a table row names a data declaration the kernel does not hold; this is a bug in antt: please report this");
                    let decl = &d.cons[c.con as usize];
                    let terms = globals.terms();
                    let fields = (0..decl.fields.len())
                        .map(|k| {
                            let (fname, _) = terms.field(decl.fields, k);
                            let fname = terms.name_str(fname).to_string();
                            let recursive = match decl.kinds[k] {
                                antt_terms::data::FieldKind::Ext => Recursion::None,
                                antt_terms::data::FieldKind::Rec { arity: 0, .. } => {
                                    Recursion::Direct
                                }
                                antt_terms::data::FieldKind::Rec { arity, .. } => {
                                    Recursion::Infinitary { arity }
                                }
                            };
                            FieldInfo {
                                name: (fname != "_").then_some(fname),
                                implicit: g.telescope.get(k).cloned().flatten(),
                                recursive,
                            }
                        })
                        .collect();
                    // (a face term is scoped in the parameters, then all the fields, then the
                    // dimensions; recursive field `k` is level `params + k` there)
                    let faces_name_hyp = decl.path.as_ref().is_some_and(|p| {
                        let np = d.params.len() as u32;
                        let depth = np + decl.fields.len() as u32 + decl.dims;
                        (0..decl.fields.len()).any(|k| {
                            matches!(decl.kinds[k], antt_terms::data::FieldKind::Rec { .. })
                                && (p.boundary.iter()).any(|(_, face)| {
                                    crate::elab::derived::mentions(
                                        terms,
                                        *face,
                                        depth,
                                        np + k as u32,
                                    )
                                })
                        })
                    });
                    // (some face IS a bare recursive field: `dp x i [ i = 1 ↦ x ]`)
                    let face_is_rec_field = decl.path.as_ref().is_some_and(|p| {
                        let np = d.params.len() as u32;
                        let depth = np + decl.fields.len() as u32 + decl.dims;
                        (0..decl.fields.len()).any(|k| {
                            matches!(decl.kinds[k], antt_terms::data::FieldKind::Rec { .. })
                                && (p.boundary.iter()).any(|(_, face)| {
                                    matches!(terms.get(*face), antt_terms::syntax::Tm::Var(ix)
                                        if ix.0 == depth - 1 - (np + k as u32))
                                })
                        })
