// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A table row as another group's elaboration sees it ([`Row`]) and as the cache hashes it ([`rhash`]).
//! The macro below writes both from ONE list of fields, so that elaboration cannot read a field that the
//! hash leaves out: a saved result that depended on one would not go stale.
//!
//! WHAT THIS DOES NOT PREVENT. A method of `Writer` that writes less than its field holds. Code that
//! orders the ids in a row: they are numbers of this run, and the hash leaves them out.
//! [`Blocks::shared_with`] compares a block's file, which the hash leaves out: [`rhash`] says why that
//! does no harm.

use crate::ast::{GlobalId, ImplicitBinder};
use crate::elab::{BlockId, Global, KernelRef, ModulePrefix, Table, determined};
use crate::scope::GlobalKind;
use antt_terms::Globals;
use antt_text::hash::{Digest, Sha256};
use std::cell::RefCell;
use std::sync::Arc;

const HELD: &str = "what a row stands for is there when the row is hashed";

/// `listed`: the fields of [`Global`] that a [`Row`] has, each with its type there and how it is made from
/// the table's. The method of [`Writer`] that has the field's name writes it into the hash; they are
/// hashed in this order. `left_out`: every other field of `Global`. A field of `Global` in neither list
/// does not compile.
macro_rules! row {
    (
        listed { $( $(#[$doc:meta])* $field:ident: $ty:ty = |$x:ident| $make:expr; )* }
        left_out { $( $out:ident; )* }
    ) => {
        /// What the elaboration of another group may learn from a table row: the fields that the row's
        /// hash covers, under the names that they have in [`Global`].
        /// ```
        /// fn hashed(row: antt_elab::incr::row::Row<'_>) -> usize {
        ///     row.telescope.len()
        /// }
        /// ```
        /// ```compile_fail,E0609
        /// fn where_it_was_declared(row: antt_elab::incr::row::Row<'_>) {
        ///     let _ = row.site;
        /// }
        /// ```
        /// ```compile_fail,E0609
        /// fn its_modules_prefix(row: antt_elab::incr::row::Row<'_>) {
        ///     let _ = row.home;
        /// }
        /// ```
        /// ```compile_fail,E0616
        /// fn a_blocks_file(row: antt_elab::incr::row::Row<'_>) {
        ///     let _ = row.module.0[0].0.file;
        /// }
        /// ```
        #[derive(Clone, Copy)]
        pub struct Row<'a> {
            $( $(#[$doc])* pub $field: $ty, )*
        }

        impl<'a> Row<'a> {
            pub(crate) fn of(row: &'a Global) -> Row<'a> {
                // If rustc stops here and says that the pattern requires `..`, it does not: a field of
                // `Global` is in neither list of `row!` below. Put it in one.
                let Global { $( $field, )* $( $out: _, )* } = row;
                Row { $( $field: { let $x = $field; $make }, )* }
            }

            fn walk(&self, w: &Writer<'_>) {
                $( w.$field(self.$field); )*
            }
        }
    };
}

row! {
    listed {
        name: &'a String = |x| x;
        kind: GlobalKind = |x| *x;
        /// what the kernel admitted for it, or `Unadmitted`
        kernel: KernelRef = |x| *x;
        level_names: &'a Vec<String> = |x| x;
        level_bounds: &'a antt_text::copy::LevelBounds = |x| x;
        /// the leading Π-binders of the declared type, in order, `Some` for an implicit one
        telescope: &'a Arc<[Option<ImplicitBinder>]> = |x| x;
        /// per position of `telescope`: how an implicit one is determined
        determined: &'a Vec<Option<determined::How>> = |x| x;
        /// the `module _` blocks it was declared in
        module: Blocks<'a> = |x| {
            let ModulePrefix { blocks } = x;
            Blocks(blocks)
        };
        /// for a `ruleset`: its members in the order written; empty in every other row
        set: &'a crate::elab::Members = |x| x;
        /// for a definition: marked `unfoldable` where it is declared
        unfoldable: bool = |x| *x;
        /// [`crate::elab::Global::private`]
        private: bool = |x| *x;
        /// [`crate::elab::Global::axiom`]
        axiom: bool = |x| *x;
        /// [`crate::elab::Global::pattern`]
        pattern: bool = |x| *x;
        /// [`crate::elab::Global::instance`]
        instance: bool = |x| *x;
        /// [`crate::elab::Global::lends`]
        lends: &'a Vec<crate::elab::Listed> = |x| x;
    }
    left_out {
        // an edit above the declaration moves its span: with the span in the hash, each such edit would
        // look like a change of the row
        site;
        // read only to make the stable name of a row that stands for nothing in the kernel, by which a read
        // finds it (`incr::row_name`)
        home;
    }
}

/// The `module _` blocks that a name was declared in. The field is private: [`Blocks::shared_with`] is
/// the only question. (A block's file is no secret for that: asking with one made-up `mine` after
/// another finds it.)
#[derive(Clone, Copy)]
pub struct Blocks<'a>(&'a [(BlockId, u32, u32)]);

impl<'a> Blocks<'a> {
    /// For the core, which asks of a block's file what [`Blocks::shared_with`] asks.
    pub(crate) fn for_the_core(self) -> Vec<antt_tree::rows::Block> {
        crate::trees::rows::blocks(self.0)
    }

    /// How many parameters they have together.
    pub fn parameters(self) -> u32 {
        self.0.iter().map(|b| b.2).sum()
    }

    /// Whether the name takes what `passes` gives: its first blocks have that many level parameters.
    pub fn take(self, passes: &crate::ast::Passes) -> bool {
        ModulePrefix::first_takes(self.0, passes)
    }

    /// How many levels a line gives to the module, or the named block, in which the name was declared.
    pub fn levels_of_its_module(self) -> u32 {
        antt_tree::rows::Block::to_the_last_named(&self.for_the_core()).0
    }

    /// [`antt_tree::rows::Block::lines_may_give`]
    pub(crate) fn lines_may_give(self) -> impl Iterator<Item = (u32, u32)> + 'a {
        ModulePrefix::lines_may_give(self.0)
    }

    /// `mine`: the blocks that the declaration being elaborated stands in. If the name was declared under
    /// some of them: how many leading level parameters and context entries a use of it is applied to
    /// silently (spec §4.12 "a reference from inside the block to a sibling"). `None` if they share
    /// none: the name is met from outside its blocks and has its full type.
    pub fn shared_with(self, mine: &ModulePrefix) -> Option<(u32, u32)> {
        // the blocks both stand in: the common prefix (a name of an inner block met, after the
        // block closed, from the outer one is applied to the outer one's variables and takes
        // the inner one's parameters as arguments)
        let shared = (self.0.iter().zip(&*mine.blocks))
            .take_while(|(a, b)| a.0 == b.0)
            .count();
        if shared == 0 {
            return None;
        }
        let (levels, params) = self.0[..shared]
            .iter()
            .fold((0, 0), |(l, p), b| (l + b.1, p + b.2));
        Some((levels, params))
    }
}

/// The bytes that [`rhash`] hashes, while they are gathered. One method for each field of [`Row`], named
/// as the field is, writes that field.
struct Writer<'t> {
    table: &'t Table,
    globals: &'t Globals,
    buf: RefCell<Vec<u8>>,
}

impl Row<'_> {
    /// The sealed constant or the symbol by which a line that names it opens something.
    pub(crate) fn opens_by(&self) -> Option<antt_terms::syntax::DefId> {
        match (self.kind, self.kernel) {
            (_, KernelRef::Sealed(d)) | (GlobalKind::Bundle, KernelRef::Def(d)) => Some(d),
            _ => None,
        }
    }
}

impl Writer<'_> {
    fn s(&self, x: &str) {
        let mut b = self.buf.borrow_mut();
        b.extend_from_slice(&(x.len() as u64).to_le_bytes());
        b.extend_from_slice(x.as_bytes());
    }

    fn name(&self, name: &str) {
        self.s(name);
    }

    /// The sort or record that it belongs to goes in by NAME: ids are per-run.
    fn kind(&self, kind: GlobalKind) {
        match &kind {
            GlobalKind::Def => self.s("def"),
            GlobalKind::Sort => self.s("sort"),
            GlobalKind::Con { sort } => {
                self.s("con");
                self.s(&self.table.get(*sort).name);
            }
            GlobalKind::Record => self.s("record"),
            GlobalKind::Field {
                record,
                index,
                fixity,
                public,
                opened,
            } => {
                self.s("field");
                self.s(&self.table.get(*record).name);
                self.s(&index.to_string());
                self.s(&format!("{fixity:?}"));
                self.s(if *public { "pub" } else { "private" });
                if let Some(public) = opened {
                    self.s(if *public { "pub open" } else { "open" });
                }
            }
            GlobalKind::Lifted => self.s("lifted"),
            GlobalKind::Set => self.s("set"),
            GlobalKind::Bundle => self.s("bundle"),
