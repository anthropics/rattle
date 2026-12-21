

























                                        *face,
                                        depth,
                                        if ix.0 == depth - 1 - (np + k as u32))
                                        np + k as u32,
                                        terms,
                                    )
                                    crate::elab::derived::mentions(
                                    matches!(terms.get(*face), antt_terms::syntax::Tm::Var(ix)
                                    Recursion::Direct
                                    Recursion::Infinitary { arity }
                                && (p.boundary.iter()).any(|(_, face)| {
                                && (p.boundary.iter()).any(|(_, face)| {
                                antt_terms::data::FieldKind::Ext => Recursion::None,
                                antt_terms::data::FieldKind::Rec { arity, .. } => {
                                antt_terms::data::FieldKind::Rec { arity: 0, .. } => {
                                implicit: g.telescope.get(k).cloned().flatten(),
                                name: (fname != "_").then_some(fname),
                                recursive,
                                }
                                }
                                })
                                })
                            FieldInfo {
                            let (fname, _) = terms.field(decl.fields, k);
                            let fname = terms.name_str(fname).to_string();
                            let recursive = match decl.kinds[k] {
                            matches!(decl.kinds[k], antt_terms::data::FieldKind::Rec { .. })
                            matches!(decl.kinds[k], antt_terms::data::FieldKind::Rec { .. })
                            }
                            };
                        (0..decl.fields.len()).any(|k| {
                        (0..decl.fields.len()).any(|k| {
                        .collect();
                        .data(s.data)
                        .expect("internal error in the compiler of matches: a table row names a data declaration the kernel does not hold; this is a bug in antt: please report this");
                        .map(|k| {
                        dims: decl.dims,
                        face_is_rec_field,
                        faces_name_hyp,
                        fields,
                        global: gid,
                        let depth = np + decl.fields.len() as u32 + decl.dims;
                        let depth = np + decl.fields.len() as u32 + decl.dims;
                        let np = d.params.len() as u32;
                        let np = d.params.len() as u32;
                        name: antt_text::names::bare(&g.name).into(),
                        | (GlobalKind::Con { .. }, KernelRef::Con(_))
                        })
                        })
                        })
                    #[expect(clippy::disallowed_methods, reason = "as on the arm for a sort, above")]
                    #[expect(clippy::disallowed_methods, reason = "the directory of every data type. It is filled on no one group's behalf; TableData notes a look for each answer, and the hash of a sort's or a constructor's row holds its declaration's hash (which covers the fields' names, as the names of bound variables)")]
                    && (all.iter()).all(|c| c.name.starts_with(|it: char| it.is_ascii_uppercase()))
                    (&g.kind, g.kernel),
                    (GlobalKind::Sort, KernelRef::Sort(_))
                    // (a face term is scoped in the parameters, then all the fields, then the
                    // (some face IS a bare recursive field: `dp x i [ i = 1 ↦ x ]`)
                    // dimensions; recursive field `k` is level `params + k` there)
                    debug_assert_eq!(first, gid, "one table row per kernel constructor");
                    let d = globals
                    let d = globals.data(c.data).expect("internal error in the compiler of matches: a table row names a data declaration the kernel does not hold; this is a bug in antt: please report this");
                    let decl = &d.cons[c.con as usize];
                    let face_is_rec_field = decl.path.as_ref().is_some_and(|p| {
                    let faces_name_hyp = decl.path.as_ref().is_some_and(|p| {
                    let fields = (0..decl.fields.len())
                    let first = *self.by_conref.entry(c).or_insert(gid);
                    let terms = globals.terms();
                    self.by_sort.insert(s, gid);
                    self.con_sort.insert(gid, *sort);
                    self.conref.insert(gid, c);
                    self.cons.entry(*sort).or_default().push(ConInfo {
                    self.cons.entry(gid).or_default();
                    self.names.insert(gid, g.name.clone());
                    self.sig_size.insert(gid, d.sorts.len());
                    });
                    });
                    });
                (GlobalKind::Con { sort }, KernelRef::Con(c)) => {
                (GlobalKind::Sort, KernelRef::Sort(s)) => {
                )
                _ => {}
                all.iter().any(|c| c.is_bare())
                cons.sort_by_key(|c| conref.get(&c.global).map_or(u32::MAX, |r| r.con));
                let conref = &self.conref;
                matches!(
                panic!("internal error in the compiler of matches: row {} of the table is on the list of filled rows and is empty; this is a bug in antt, not in the file being checked: please report this", gid.0)
                touched.push(*sort);
                |it: &str| capital(name) && capital(it) && crate::nearest::one_edit(name, it);
                }
                }
            !table.data_dir.behind(table.cells()),
            "internal error in the compiler of matches: its directory of data declarations covers {} of the table's {} filled rows, and one filled since is a sort or constructor; this is a bug in antt, not in the file being checked: please report this",
            "internal error in the compiler of matches: the table has fewer rows than its directory of data declarations covers; this is a bug in antt, not in the file being checked: please report this"
            && self.each_looked_at(sort).is_some_and(|all| {
            (self.table.about_data(c.data.0)).find_map(|part| part.data_dir.by_conref.get(&c));
            .any(|g| {
            .cons
            .cons
            .cons
            .dir(sort)
            .dir(sort)
            .field("con_sort", &self.con_sort)
            .field("conref", &self.conref)
            .field("cons", &self.cons)
            .field("covered", &self.covered)
            .field("names", &self.names)
            .field("sig_size", &self.sig_size)
            .filter(|c| c.is_bare())
            .filter_map(|g| rows[(g.0 - first) as usize].get())
            .find(|c| c.global == con)
            .find(|c| c.name == name)?;
            .finish_non_exhaustive()
            .get(&sort)
            .get(&sort)?
            .get(sort)?
            .iter()
            .iter()
            .map(|c| (c.name.as_str(), c.global));
            .map_or(&[][..], Vec::as_slice);
            clippy::disallowed_fields,
            clippy::disallowed_methods,
            if let (GlobalKind::Con { sort }, KernelRef::Con(_)) = (&g.kind, g.kernel) {
            if let Some(cons) = self.cons.get_mut(&sort) {
            let capital = |it: &str| it.starts_with(char::is_uppercase);
            let g = rows[(gid.0 - first) as usize].get().unwrap_or_else(|| {
            let near =
            match (&g.kind, g.kernel) {
            reason = "as `TableData::new`"
            return (bare.find(|it| near(it.0))).map(|(near, c)| (near.to_string(), c));
            self.covered <= filled.len(),
            self.rec.looked_at(c.global);
            self.rec.looked_at(row);
            table.cells().2.len()
            table.data_dir.covered,
            }
            }
            }
            })
            })
            });
        #[expect(
        &mut self,
        &self,
        &self,
        &self.table.part(g).0.data_dir
        (filled[self.covered..].iter())
        (first, rows): (u32, &[crate::elab::RowCell]),
        (self.table.about_data(s.data.0)).find_map(|part| part.data_dir.by_sort.get(&s))
        );
        );
        )]
        // (a declaration's constructors are filled one after another, so this removes every repeat)
        // (one character: `B` beside `A` is a variable's ordinary name)
        // methods are peeled off the eliminator's type in the KERNEL's constructor order
        // the sorts that gained a constructor: their lists are put back in the kernel's order
        all.iter().for_each(|c| self.rec.looked_at(c.global));
        assert!(
        assert!(
        clippy::disallowed_fields,
        clippy::disallowed_fields,
        clippy::disallowed_fields,
        clippy::disallowed_methods,
        clippy::disallowed_methods,
        clippy::disallowed_methods,
        cons
        crate::nearest::nearest(name, bare).map(|(_, near, c)| (near.to_string(), c))
        data: antt_terms::syntax::DataId,
        f.debug_struct("DataDir")
        filled: &[GlobalId],
        for &gid in &filled[from..] {
        for c in cons {
        for sort in touched {
        found
        found: Option<&GlobalId>,
        globals: &antt_terms::Globals,
        if let Some(row) = found.or_else(|| by_now(self.by_sort(first))) {
        if name.chars().nth(3).is_none() {
        let all = self.dir(sort).cons.get(&sort)?;
        let by_now = |row: Option<&GlobalId>| self.table.listed_by_now(*row?);
        let con = self
        let cons = self
        let first = antt_terms::syntax::SortRef { data, sort: 0 };
        let found =
        let found = by_now(found);
        let from = self.covered;
        let mut bare = (self.each_looked_at(sort)?.iter())
        let mut touched: Vec<GlobalId> = Vec::new();
        let sort = self.dir(con).con_sort.get(&con)?;
        name.chars().nth(1).is_some()
        name.chars().nth(1)?;
        name: &str,
        reason = "an assertion that the directory of data declarations is up to date, and the borrow of it: TableData notes a look for each answer"
        reason = "as `TableData::new`"
        reason = "as `TableData::new`"
        self.by_kernel_id(found, c.data)
        self.by_kernel_id(self.by_sort(s), s.data)
        self.covered
        self.covered = filled.len();
        self.dims == 0 && self.fields.iter().all(|f| f.implicit.is_some())
        self.dir(*sort)
        self.dir(con).conref.get(&con).copied()
        self.rec.looked_at(con);
        self.rec.looked_at(con);
        self.rec.looked_at(sort);
        self.rec.looked_at(sort);
        self.rec.looked_at(sort);
        self.rec.looked_at(sort);
        Some(all)
        Some(con.global)
        sort: GlobalId,
        TableData { table, rec }
        touched.dedup();
        }
        }
        }
        }
        }
    #[expect(
    #[expect(
    #[expect(
    ) -> Option<(String, GlobalId)> {
    ) -> Option<GlobalId> {
    ) {
    )]
    )]
    )]
    /// # Panics
    /// ([`crate::nearest`]), with that name. A name of two or three characters takes instead the first declared that is one edit away, if both begin with a capital. A name of one character takes none.
    /// (`dp x i [ i = 1 ↦ x ]`): beneath SOLVED index equations (matches §7.9) no case for it can be admitted
    /// (`dp y i [i = 0 ↦ ds y]`, `squash x y i [i = 0 ↦ x | …]`): read through the eliminator,
    /// (It reaches the session's task boundary and rejects the declaration.)
    /// `(z̄ : B̄) → X …`: the hypothesis is a function of the same `arity`
    /// `merid a i`, a quotient's `eq a b r i [i = 0 ↦ cls a | …]`)
    /// A constructor's description by its own global id.
    /// a path constructor whose declared boundary mentions one of its own RECURSIVE fields
    /// a sort of the signature (any sort of it, for a mutual signature): the eliminator's
    /// and goal displays; binding is positional)
    /// bare field, the hypothesis itself — so the case's cube type names hypotheses; false for a point
    /// constructor and for faces over external fields or earlier constructors only (`loop`,
    /// constructor — one the directory should hold and does not.
    /// cube over them with the boundary's faces prescribed (an `elim` case binds them after the
    /// dimension parameters after the fields: non-zero for a path constructor, whose case is a
    /// Extend the directory to the end of `filled`: the ids of the table's filled rows in the order
    /// fields; clauses over such a sort are refused)
    /// How many of the table's filled rows the directory covers, in the order they were filled.
    /// If a row filled since the table's directory was extended is an admitted sort or constructor:
    /// method binds a hypothesis right after the field
    /// not a recursive field
    /// Notes a look at `found`. On a miss, at the first sort of declaration `data`: a miss tells the caller
    /// of each of its declaration's constructors ([`crate::incr::row`]): so a "no" is looked at again if the type gains one.
    /// Of the constructors of the sort `sort` that a bare word can match, those with no explicit field and no dimension, the one whose declared name is nearest to `name`
    /// rows were entered and [`Table::index_data`] was not called before compiling against them.
    /// some face of the declared boundary IS one of the constructor's own recursive fields, bare
    /// such a face is the sibling case applied at that field's induction hypothesis — or, for a
    /// that the declaration has no sort or constructor of that number.
    /// The constructor of the sort `sort` that was declared under the bare name `name`. One look, at the sort's row, whose hash holds the name
    /// the constructor's entry in the elaborator's table
    /// The constructors of `sort`, each listed as read: for an answer that turns on which fields are implicit, which only a constructor's own row holds.
    /// The constructors of a sort in declaration order — the order of an eliminator's methods.
    /// The directory that has the row `g`.
    /// the field's binder, if it is implicit
    /// the field's name as declared, if the constructor's type names it (for case skeletons
    /// the inverse of `conref`
    /// The scope global of a kernel constructor (the inverse of [`Self::con_ref`]).
    /// the table's global for each kernel sort, for reading a value's head back
    /// they were filled, from the first on. `rows`: the table's cells, by id.
    /// Whether `sort` has a constructor with no explicit field, each of its constructors begins with a Latin capital, and `name` has more than one character.
    /// Whether a row filled since the directory was last extended is an admitted sort or
    /// Whether its name alone is a pattern: it has no explicit field and no dimension.
    /// without the named blocks around
    by_conref: Map<antt_terms::syntax::ConRef, GlobalId>,
    by_sort: Map<antt_terms::syntax::SortRef, GlobalId>,
    con_sort: Map<GlobalId, GlobalId>,
    conref: Map<GlobalId, antt_terms::syntax::ConRef>,
    cons: Map<GlobalId, Vec<ConInfo>>,
    covered: usize,
    Direct,
    fn behind(&self, (first, rows, filled): (u32, &[crate::elab::RowCell], &[GlobalId])) -> bool {
    fn by_kernel_id(
    fn by_sort(&self, s: antt_terms::syntax::SortRef) -> Option<&'t GlobalId> {
    fn constructors(&self, sort: GlobalId) -> &[ConInfo] {
    fn constructors(&self, sort: GlobalId) -> &[ConInfo];
    fn dir(&self, g: GlobalId) -> &'t DataDir {
    fn each_looked_at(&self, sort: GlobalId) -> Option<&Vec<ConInfo>> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    Infinitary { arity: u32 },
    names: Map<GlobalId, String>,
    None,
    pub dims: u32,
    pub face_is_rec_field: bool,
    pub faces_name_hyp: bool,
    pub fields: Vec<FieldInfo>,
    pub fn con_ref(&self, con: GlobalId) -> Option<antt_terms::syntax::ConRef> {
    pub fn constructor_named(&self, sort: GlobalId, name: &str) -> Option<GlobalId> {
    pub fn constructors_of_any(&self, con: GlobalId) -> Option<&ConInfo> {
    pub fn global_of_conref(&self, c: antt_terms::syntax::ConRef) -> Option<GlobalId> {
    pub fn global_of_sort(&self, s: antt_terms::syntax::SortRef) -> Option<GlobalId> {
    pub fn new(table: &'t Table, rec: &'t crate::incr::Recorder) -> TableData<'t> {
    pub global: GlobalId,
    pub implicit: Option<ImplicitBinder>,
    pub name: Option<String>,
    pub name: String,
    pub recursive: Recursion,
    pub(crate) fn all_capitals(&self, sort: GlobalId, name: &str) -> bool {
    pub(crate) fn bare_constructor_near(
    pub(crate) fn catch_up(
    pub(crate) fn covered(&self) -> usize {
    pub(crate) fn is_bare(&self) -> bool {
    rec: &'t crate::incr::Recorder,
    sig_size: Map<GlobalId, usize>,
    table: &'t Table,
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
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, PartialEq, Eq, Debug)]
#[derive(Clone, PartialEq, Eq, Debug)]
#[derive(Default, PartialEq)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! [`DataDir`]'s, are private to this file.
//! cannot reach past the questions: [`TableData`] notes a look for each answer, and its fields, like
//! that answers its questions. They stand in a file of their own so that the compiler
//! The directory of the admitted data declarations that the compiler of matches reads, and the borrowed form of it
/// `constructors` also at each constructor's. When the group ends, the session makes each look a read
/// A borrowed view of the table's [`DataDir`] that answers [`DataInfo`] from it. Each question notes a
/// alike.
/// FILLED; [`Table::index_data`] extends it, and says when the session calls it. An entry depends
/// from its table of admitted declarations.
/// How a constructor field recurs into the signature being eliminated.
/// in the group's record.
/// in. `by_conref` is the inverse of `conref`; two directories that differ in `by_sort` alone print
/// is part of the session's [`Table`] and covers the first `covered()` rows in the order they were
/// look at the row that it asks about or finds ([`crate::incr::Recorder::looked_at`]), and
/// only on its own row (a sort's or constructor's row is never written after it is filled) and
/// The constructors of data sorts, by the scope checker's identities. The session implements it
/// The directory of the admitted data declarations, keyed by [`GlobalId`]. It
/// the kernel's declaration, never on when it is made.
/// Without the two tables keyed by the kernel's references, which have no order to print them
impl ConInfo {
impl DataDir {
impl DataInfo for TableData<'_> {
impl std::fmt::Debug for DataDir {
impl<'t> TableData<'t> {
pub enum Recursion {
pub struct ConInfo {
pub struct DataDir {
pub struct FieldInfo {
pub struct TableData<'t> {
pub trait DataInfo {
use crate::ast::{GlobalId, ImplicitBinder};
use crate::elab::{KernelRef, Table};
use crate::hash::Map;
use crate::scope::GlobalKind;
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
