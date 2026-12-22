


































                            self.s(&format!("tail {c} {p} {}", name(*d)));
                        ("below", below),
                        ("Below", below_ty),
                        ("belows", belows),
                        ("diag", diag),
                        ("discrete_by_fields", discrete),
                        ("noConfusion", no_confusion),
                        ("noConfusionFn", no_confusion_fn),
                        ("recBelow", rec),
                        ("set_by_fields", is_set),
                        for (p, d) in hs {
                        self.s(&format!("ap {c} {}", name(*d)));
                        self.s(&format!("{tag} {}", d.map(name).unwrap_or_default()));
                        }
                    // (where in `Table::derived` this entry was found: the declaration's id is per-run,
                    // the sort's number is written above)
                    ] {
                    _ => "kdef",
                    ap,
                    below,
                    below_ty,
                    belows,
                    diag,
                    discrete,
                    for (c, d) in ap {
                    for (c, hs) in tails {
                    for (tag, d) in [
                    is_set,
                    kappa,
                    KernelRef::Sealed(_) => "ksealed",
                    let line = self.table.whether_it_waits_or_not(line);
                    let name = |d| self.globals.def(d).expect(HELD).name.to_string();
                    let row = self.table.field((r, i)).expect(HELD);
                    level_names,
                    no_confusion,
                    no_confusion_fn,
                    rec,
                    self.module(Blocks(&line.module.blocks));
                    self.s(&c.name);
                    self.s(&format!("field {i} {}", self.table.get(*row).name));
                    self.s(&format!("levels {level_names:?} {kappa}"));
                    self.s(if *public { "pub open" } else { "open" });
                    sort: _,
                    tails,
                    }
                    }
                    }
                "the hash of a row that waits is the one that its module's checked file states, kept from the row's entering on"
                $( w.$field(self.$field); )*
                // (a sealed constant's mention elaborates to a different term from a plain definition's, so the two must
                // (per-run. `Blocks::shared_with` does compare it: `rhash`'s doc says why the number is enough)
                // (where a line stands says where its arguments mean something)
                // `Global` is in neither list of `row!` below. Put it in one.
                // hash apart)
                // If rustc stops here and says that the pattern requires `..`, it does not: a field of
                file: _,
                fixity,
                for c in &self.globals.data(data).expect(HELD).cons {
                for i in 0..self.globals.record(r).expect(HELD).fields.len() as u32 {
                for line in e.passes.rows().map(crate::ast::GlobalId) {
                if let Some(crate::elab::derived::SortDerived {
                if let Some(public) = opened {
                index,
                let Global { $( $field, )* $( $out: _, )* } = row;
                let hash = self.table.hashes(self.globals).data_hash(data);
                let hash = self.table.hashes(self.globals).data_hash(data);
                let hash = self.table.hashes(self.globals).record_hash(r);
                let iface_hash = self.table.hashes(self.globals).iface_hash(d);
                module: crate::scope::ModuleId(number),
                opened,
                public,
                record,
                Row { $( $field: { let $x = $field; $make }, )* }
                self.s("con");
                self.s("field");
                self.s("kcon");
                self.s("krecord");
                self.s("ksort");
                self.s("ktactic");
                self.s("tactic");
                self.s(&format!("{:?}", hash.expect(HELD)));
                self.s(&format!("{:?}", hash.expect(HELD)));
                self.s(&format!("{:?}", iface_hash.expect(HELD)));
                self.s(&format!("{besides:?}"));
                self.s(&format!("{con} {:?}", hash.expect(HELD)));
                self.s(&format!("{fixity:?}"));
                self.s(&format!("{shapes:?}"));
                self.s(&index.to_string());
                self.s(&self.table.get(*record).name);
                self.s(&self.table.get(*sort).name);
                self.s(&self.table.passes_said(self.globals, &e.passes));
                self.s(&sort.to_string());
                self.s(if *public { "pub" } else { "private" });
                self.s(match kernel {
                self.s(self.table.tactic_identity(number));
                {
                }
                }
                }
                }
                }
                }) = self.table.derived_for_sort((data.0, sort))
                });
            $( $(#[$doc])* pub $field: $ty, )*
            (_, KernelRef::Sealed(d)) | (GlobalKind::Bundle, KernelRef::Def(d)) => Some(d),
            ),
            .count();
            .fold((0, 0), |(l, p), b| (l + b.1, p + b.2));
            .iter()
            .take_while(|(a, b)| a.0 == b.0)
            // (the number counts this run's tactics and stays out; what stands for the code goes in)
            // (what a call is read by; what stands for the tactic's code is hashed with the row's kernel half)
            _ => None,
            Blocks(blocks)
            fn walk(&self, w: &Writer<'_>) {
            GlobalKind::Bundle => self.s("bundle"),
            GlobalKind::Con { sort } => {
            GlobalKind::Def => self.s("def"),
            GlobalKind::Field {
            GlobalKind::Lifted => self.s("lifted"),
            GlobalKind::Record => self.s("record"),
            GlobalKind::Set => self.s("set"),
            GlobalKind::Sort => self.s("sort"),
            GlobalKind::Tactic(shapes, besides) => {
            if !e.passes.is_empty() {
            KernelRef::Con(antt_terms::syntax::ConRef { data, con }) => {
            KernelRef::Def(d) | KernelRef::Sealed(d) | KernelRef::Field(d) => {
            KernelRef::Record(r) => {
            KernelRef::Set => self.s("kset"),
            KernelRef::Sort(antt_terms::syntax::SortRef { data, sort }) => {
            KernelRef::Tactic(number) => {
            KernelRef::Unadmitted => self.s("unadmitted"),
            KernelRef::Waiting(_) => unreachable!(
            let crate::elab::BlockId {
            let ModulePrefix { blocks } = x;
            pub(crate) fn of(row: &'a Global) -> Row<'a> {
            return None;
            self.s(&format!("block {number} {l} {p}"));
            self.s(&format!("{:?}", self.table.rhash_worked_out(e.member)));
            self.s(&format!("{name} {} {fixity:?}", way.join(".")));
            self.s(&format!("{} at least {:?}", p.0, least.summands()));
            self.s(&self.table.stable_name(self.globals, e.member));
            self.s(if e.back { "back" } else { "forth" });
            self.s(l);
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
            } = block;
            } => {
        #[derive(Clone, Copy)]
        && matches!(row.kind, GlobalKind::Sort | GlobalKind::Record)
        // an edit above the declaration moves its span: with the span in the hash, each such edit would
        // block closed, from the outer one is applied to the outer one's variables and takes
        // finds it (`incr::row_name`)
        // look like a change of the row
        // read only to make the stable name of a row that stands for nothing in the kernel, by which a read
        // the blocks both stand in: the common prefix (a name of an inner block met, after the
        // the inner one's parameters as arguments)
        // the kernel identity: admitted or not, and the interface hash of what was admitted (its
        // type; a declaration's whole derived content) — ids are per-run and stay out
        ///     let _ = row.home;
        ///     let _ = row.module.0[0].0.file;
        ///     let _ = row.site;
        ///     row.telescope.len()
        /// [`crate::elab::Global::axiom`]
        /// [`crate::elab::Global::instance`]
        /// [`crate::elab::Global::lends`]
        /// [`crate::elab::Global::pattern`]
        /// [`crate::elab::Global::private`]
        /// ```
        /// ```
        /// ```
        /// ```
        /// ```
        /// ```compile_fail,E0609
        /// ```compile_fail,E0609
        /// ```compile_fail,E0616
        /// fn a_blocks_file(row: antt_elab::incr::row::Row<'_>) {
        /// fn hashed(row: antt_elab::incr::row::Row<'_>) -> usize {
        /// fn its_modules_prefix(row: antt_elab::incr::row::Row<'_>) {
        /// fn where_it_was_declared(row: antt_elab::incr::row::Row<'_>) {
        /// for a `ruleset`: its members in the order written; empty in every other row
        /// for a definition: marked `unfoldable` where it is declared
        /// hash covers, under the names that they have in [`Global`].
        /// per position of `telescope`: how an implicit one is determined
        /// the `module _` blocks it was declared in
        /// the leading Π-binders of the declared type, in order, `Some` for an implicit one
        /// What the elaboration of another group may learn from a table row: the fields that the row's
        /// what the kernel admitted for it, or `Unadmitted`
        /// }
        /// }
        /// }
        /// }
        antt_tree::rows::Block::to_the_last_named(&self.for_the_core()).0
        axiom: bool = |x| *x;
        b.extend_from_slice(&(x.len() as u64).to_le_bytes());
        b.extend_from_slice(x.as_bytes());
        buf: RefCell::new(Vec::with_capacity(512)),
        crate::trees::rows::blocks(self.0)
        determined: &'a Vec<Option<determined::How>> = |x| x;
        for (block, l, p) in blocks {
        for (p, least) in bounds.iter() {
        for crate::elab::Listed { name, way, fixity } in names {
        for e in set {
        for l in level_names {
        globals,
        home;
        if shared == 0 {
        impl<'a> Row<'a> {
        instance: bool = |x| *x;
        kernel: KernelRef = |x| *x;
        kind: GlobalKind = |x| *x;
        left_out { $( $out:ident; )* }
        lends: &'a Vec<crate::elab::Listed> = |x| x;
        let (levels, params) = self.0[..shared]
        let mut b = self.buf.borrow_mut();
        let shared = (self.0.iter().zip(&*mine.blocks))
        level_bounds: &'a antt_text::copy::LevelBounds = |x| x;
        level_names: &'a Vec<String> = |x| x;
        listed { $( $(#[$doc:meta])* $field:ident: $ty:ty = |$x:ident| $make:expr; )* }
        match &kind {
        match (self.kind, self.kernel) {
        match kernel {
        module: Blocks<'a> = |x| {
        ModulePrefix::first_takes(self.0, passes)
        ModulePrefix::lines_may_give(self.0)
        name: &'a String = |x| x;
        pattern: bool = |x| *x;
        private: bool = |x| *x;
        pub struct Row<'a> {
        self.0.iter().map(|b| b.2).sum()
        self.s(&format!("{determined:?}"));
        self.s(&format!("{telescope:?}"));
        self.s(if axiom { "axiom" } else { "" });
        self.s(if instance { "instance" } else { "" });
        self.s(if pattern { "pattern" } else { "" });
        self.s(if private { "private" } else { "" });
        self.s(if unfoldable { "unfoldable" } else { "" });
        self.s(name);
        set: &'a crate::elab::Members = |x| x;
        site;
        Some((levels, params))
        table,
        table.members_of(g).for_each(|member| w.s(&member.name));
        telescope: &'a Arc<[Option<ImplicitBinder>]> = |x| x;
        unfoldable: bool = |x| *x;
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
        };
    #[cfg(test)]
    (
    ) => {
    // (for an admitted type, `Writer::kernel` has written these names)
    /// [`antt_tree::rows::Block::lines_may_give`]
    /// [`crate::elab::Table::rhash`]'s memo is what is asked).
    /// [`Table::rhash`] has worked it out before it came here: sets nest as deep as a text likes, so this does not recurse.)
    /// `mine`: the blocks that the declaration being elaborated stands in. If the name was declared under
    /// Each member by its direction, its stable name and its own interface hash: its signature, never its proof; a
    /// For the core, which asks of a block's file what [`Blocks::shared_with`] asks.
    /// group has ended or its module is loaded, so its hash may be asked.
    /// How many levels a line gives to the module, or the named block, in which the name was declared.
    /// How many parameters they have together.
    /// How many times [`rhash`] has been worked out on this thread (a test's, to see that
    /// list, a direction, a member's signature or a nested set changes. (A member's
    /// nested set's hash covers that set's members in turn. So a reader's `Scope` read of the set goes stale when the
    /// none: the name is met from outside its blocks and has its full type.
    /// silently (spec §4.12 "a reference from inside the block to a sibling"). `None` if they share
    /// some of them: how many leading level parameters and context entries a use of it is applied to
    /// The sealed constant or the symbol by which a line that names it opens something.
    /// The sort or record that it belongs to goes in by NAME: ids are per-run.
    /// Whether the name takes what `passes` gives: its first blocks have that many level parameters.
    buf: RefCell<Vec<u8>>,
    fn axiom(&self, axiom: bool) {
    fn determined(&self, determined: &Vec<Option<determined::How>>) {
    fn instance(&self, instance: bool) {
    fn kernel(&self, kernel: KernelRef) {
    fn kind(&self, kind: GlobalKind) {
    fn lends(&self, names: &[crate::elab::Listed]) {
    fn level_bounds(&self, bounds: &antt_text::copy::LevelBounds) {
    fn level_names(&self, level_names: &[String]) {
    fn module(&self, Blocks(blocks): Blocks<'_>) {
    fn name(&self, name: &str) {
    fn pattern(&self, pattern: bool) {
    fn private(&self, private: bool) {
    fn s(&self, x: &str) {
    fn set(&self, set: &[crate::elab::SetEntry]) {
    fn telescope(&self, telescope: &[Option<ImplicitBinder>]) {
    fn unfoldable(&self, unfoldable: bool) {
    globals: &'t Globals,
    if row.kernel == KernelRef::Unadmitted
    left_out {
    let w = Writer {
    listed {
    pub fn levels_of_its_module(self) -> u32 {
    pub fn parameters(self) -> u32 {
    pub fn shared_with(self, mine: &ModulePrefix) -> Option<(u32, u32)> {
    pub fn take(self, passes: &crate::ast::Passes) -> bool {
    pub(crate) fn for_the_core(self) -> Vec<antt_tree::rows::Block> {
    pub(crate) fn lines_may_give(self) -> impl Iterator<Item = (u32, u32)> + 'a {
    pub(crate) fn opens_by(&self) -> Option<antt_terms::syntax::DefId> {
    pub(crate) static RHASHES: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    rhash_of(table, globals, (g, table.get(g)))
    RHASHES.set(RHASHES.get() + 1);
    Row::of(row).walk(&w);
    Sha256::digest(&w.buf.borrow())
    table: &'t Table,
    w.s("antt rhash 1");
    {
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
    }
    }
    };
    };
#[cfg(test)]
#[derive(Clone, Copy)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! [`Blocks::shared_with`] compares a block's file, which the hash leaves out: [`rhash`] says why that
//! A table row as another group's elaboration sees it ([`Row`]) and as the cache hashes it ([`rhash`]).
//! does no harm.
//! hash leaves out: a saved result that depended on one would not go stale.
//! orders the ids in a row: they are numbers of this run, and the hash leaves them out.
//! The macro below writes both from ONE list of fields, so that elaboration cannot read a field that the
//! WHAT THIS DOES NOT PREVENT. A method of `Writer` that writes less than its field holds. Code that
///
/// `listed`: the fields of [`Global`] that a [`Row`] has, each with its type there and how it is made from
/// another finds it.)
/// as the field is, writes that field.
/// Ask [`Table::rhash`], which keeps the answer. For the row of a `ruleset` there is no other way: it works the members'
/// build (the build id is in every key), so it may use `Debug` forms of small enums.
/// does not compile.
/// hashed in this order. `left_out`: every other field of `Global`. A field of `Global` in neither list
/// hashes out first, and this function only looks them up.
/// in, and for a sort its constructors' names and derived-definition table, for a record its field globals — and NOT
/// interface change). A reader whose `Scope` read of this global recorded another value must
/// interface hash, level names, implicit skeleton, determinedness, the module blocks it stands
/// its site (a span in the hash would make every byte-length change above it look like an
/// re-elaborate. A block goes in by its number alone, because files are numbered afresh in every
/// run. The number is enough: every block is of the file that declares the row, whose module begins
/// sort/record it belongs to by NAME), whether the kernel admitted it and under which kernel
/// The `module _` blocks that a name was declared in. The field is private: [`Blocks::shared_with`] is
/// The bytes that [`rhash`] hashes, while they are gathered. One method for each field of [`Row`], named
/// the elaborator can learn about it short of the kernel's own terms — name, kind (with the
/// The encoding is only required to be injective within ONE kernel
/// The INTERFACE-RECORD hash of a global (`rhash`): everything
/// the only question. (A block's file is no secret for that: asking with one made-up `mine` after
/// the row's stable name.
/// The same, were `row` the row of `g`.
/// the table's. The method of [`Writer`] that has the field's name writes it into the hash; they are
const HELD: &str = "what a row stands for is there when the row is hashed";
impl Row<'_> {
impl Writer<'_> {
impl<'a> Blocks<'a> {
macro_rules! row {
pub fn rhash(table: &Table, globals: &Globals, g: GlobalId) -> Digest {
pub struct Blocks<'a>(&'a [(BlockId, u32, u32)]);
pub(crate) fn rhash_of(table: &Table, globals: &Globals, (g, row): (GlobalId, &Global)) -> Digest {
row! {
struct Writer<'t> {
thread_local! {
use antt_terms::Globals;
use antt_text::hash::{Digest, Sha256};
use crate::ast::{GlobalId, ImplicitBinder};
use crate::elab::{BlockId, Global, KernelRef, ModulePrefix, Table, determined};
use crate::scope::GlobalKind;
use std::cell::RefCell;
use std::sync::Arc;
}
}
}
}
}
}
}
}
}
