// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the table knows of a global, beyond the kernel's item.

use crate::bytes::{bytes_enum, bytes_struct};
use crate::ids::{Con, Item, Level, Sort};

#[derive(Clone, PartialEq, Debug)]
pub struct Row {
    /// as declared, without its module: in a named block `X.f`, of a field `R.f`
    pub name: String,
    pub kind: Kind,
    pub kernel: Kernel,
    /// those of its blocks first
    pub level_names: Vec<String>,
    /// parameter k is at least this level, which is over earlier parameters
    pub level_bounds: Vec<(u32, Level)>,
    /// the leading Π binders of the declared type, its blocks' parameters first; `Some` for an implicit one
    pub telescope: Vec<Option<Implicit>>,
    /// per place of `telescope`; may be shorter. A constructor's: its fields, then its type's parameters
    pub determined: Vec<Option<How>>,
    /// the blocks that it was declared in, outermost first
    pub blocks: Vec<Block>,
    /// of a `ruleset`: its members as written
    pub set: Vec<Member>,
    /// whoever can name it may unfold it; else its own module and those below it alone
    pub unfoldable: bool,
    /// not marked `pub`
    pub private: bool,
    pub axiom: bool,
    /// an `abbrev` whose name may head a pattern
    pub pattern: bool,
    pub instance: bool,
    /// of a field with an `open` line under it: the names listed; empty for `*`
    pub lends: Vec<Listed>,
}

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Kind {
    Def,
    Sort,
    Con {
        sort: Item,
    },
    Record,
    /// the projection function `R.f`
    Field {
        record: Item,
        index: u32,
        fixity: Option<Fixity>,
        public: bool,
        /// an `open` line stands under it; whether that is `pub`
        opened: Option<bool>,
    },
    Lifted,
    Set,
    Tactic,
}

/// What a row stands for in the kernel.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Kernel {
    Def(u32),
    /// a constant of type `A [ψ ↦ u]`; a mention is the reference itself, of type `A`
    Sealed(u32),
    /// what `unfolding K = (f, g)` declares
    Symbol(u32),
    Sort(Sort),
    Con(Con),
    Record(u32),
    /// the definition `R.f`
    Field(u32),
    Set,
    /// the number finds its code
    Tactic(u32),
    /// it had holes or was refused: what names it is refused for that
    Unadmitted,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Implicit {
    pub name: String,
    /// `⦃x⦄`
    pub instance: bool,
}

/// How an implicit place is determined (s4 §4.11). `None` in a row: it is not, or the place is explicit or an instance.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum How {
    /// By a later explicit argument's type. Bit k: the place k + 1 later tells it exactly.
    ByArguments(u64),
    ByResult,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Block {
    pub file: u32,
    /// its number in the file; from [`Block::NAMED`] on of a named block, and `u32::MAX` for the `module` line
    pub number: u32,
    pub levels: u32,
    pub params: u32,
}

impl Block {
    pub const NAMED: u32 = 1 << 31;

    /// How many levels and parameters `use` lines may give to a name of these blocks: those up to the end of one of them, the fewest
    /// first, and those of the `module` line at least.
    pub fn lines_may_give(all: impl Iterator<Item = Block>) -> impl Iterator<Item = (u32, u32)> {
        let mut all = all.peekable();
        let none = all.peek().is_none_or(|b| b.number != u32::MAX);
        let sums = all.scan((0, 0), |sum, b| {
            *sum = (sum.0 + b.levels, sum.1 + b.params);
            Some(*sum)
        });
        none.then_some((0, 0)).into_iter().chain(sums)
    }

    /// The levels and parameters as far as the last block that a line can apply: a named one, or the `module` line's.
    pub fn to_the_last_named(all: &[Block]) -> (u32, u32) {
        let last = all.iter().rposition(|b| b.number >= Block::NAMED);
        let upto = all[..last.map_or(0, |it| it + 1)].iter();
        upto.fold((0, 0), |sum, b| (sum.0 + b.levels, sum.1 + b.params))
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Fixity {
    /// 0 none, 1 left, 2 right
    pub assoc: u8,
