



















            (s.0 + 1, s.1 + b.levels, s.2 + b.params)
            *sum = (sum.0 + b.levels, sum.1 + b.params);
            Some(*sum)
        (sum.0 > 0).then_some((sum.1, sum.2))
        /// an `open` line stands under it; whether that is `pub`
        Block::lines_may_give(self.blocks.iter().copied())
        fixity: Option<Fixity>,
        index: u32,
        let last = all.iter().rposition(|b| b.number >= Block::NAMED);
        let mut all = all.peekable();
        let none = all.peek().is_none_or(|b| b.number != u32::MAX);
        let same = |(a, b): &(&Block, &Block)| (a.file, a.number) == (b.file, b.number);
        let shared = self.blocks.iter().zip(mine).take_while(same);
        let sum = shared.fold((0, 0, 0), |s, (b, _)| {
        let sums = all.scan((0, 0), |sum, b| {
        let upto = all[..last.map_or(0, |it| it + 1)].iter();
        none.then_some((0, 0)).into_iter().chain(sums)
        opened: Option<bool>,
        public: bool,
        record: Item,
        self.blocks.iter().map(|b| b.params).sum()
        sort: Item,
        upto.fold((0, 0), |sum, b| (sum.0 + b.levels, sum.1 + b.params))
        });
        });
    /// 0 none, 1 left, 2 right
    /// `Y.@belows`, of the first sort of a block
    /// `Y.Below`
    /// `Y.discrete_by_fields`
    /// `Y.no_confusion`
    /// `Y.NoConfusion`
    /// `Y.rec_below`
    /// `Y.set_by_fields`
    /// `⦃x⦄`
    /// a constant of type `A [ψ ↦ u]`; a mention is the reference itself, of type `A`
    /// an `abbrev` whose name may head a pattern
    /// as declared, without its module: in a named block `X.f`, of a field `R.f`
    /// By a later explicit argument's type. Bit k: the place k + 1 later tells it exactly.
    /// constructor, `Y.ap_c`
    /// first, and those of the `module` line at least.
    /// for each constructor that `ap` has: (dependent place d, `Y.tail_c_d`)
    /// How many leading levels and context entries a use inside `mine` is applied to silently (s4 §4.12). `None`: no block is shared.
    /// How many levels and parameters `use` lines may give to a name of these blocks: those up to the end of one of them, the fewest
    /// it had holes or was refused: what names it is refused for that
    /// its number in the file; from [`Block::NAMED`] on of a named block, and `u32::MAX` for the `module` line
    /// marked `←`
    /// not marked `pub`
    /// of a `ruleset`: its members as written
    /// of a field with an `open` line under it: the names listed; empty for `*`
    /// parameter k is at least this level, which is over earlier parameters
    /// per place of `telescope`; may be shorter. A constructor's: its fields, then its type's parameters
    /// the blocks that it was declared in, outermost first
    /// the definition `R.f`
    /// the labels that lead to it from the opened field
    /// the leading Π binders of the declared type, its blocks' parameters first; `Some` for an implicit one
    /// The levels and parameters as far as the last block that a line can apply: a named one, or the `module` line's.
    /// the name of the one more level that most of them take
    /// the number finds its code
    /// the projection function `R.f`
    /// the row of the definition whose body lists them: `λ params. D {levels} terms`
    /// those of its blocks first
    /// what `unfolding K = (f, g)` declares
    /// whoever can name it may unfold it; else its own module and those below it alone
    0 Def(a), 1 Sealed(a), 2 Sort(a), 3 Con(a), 4 Record(a), 5 Field(a), 6 Set, 7 Tactic(a), 8 Unadmitted, 9 Symbol(a)
    0 Def, 1 Sort, 2 Con { sort }, 3 Record, 4 Field { record, index, fixity, public, opened }, 5 Lifted, 6 Set, 7 Tactic
    ap,
    axiom,
    back,
    below,
    below_ty,
    belows,
    blocks,
    ByArguments(u64),
    ByResult,
    Con {
    Con(Con),
    Def(u32),
    Def,
    determined,
    diag,
    discrete,
    Field {
    Field(u32),
    file,
    instance,
    is_set,
    kappa
    kernel,
    kind,
    lends
    level_bounds,
    level_names,
    level_names,
    Levels(Vec<Option<Level>>),
    levels,
    Lifted,
    member,
    name,
    no_confusion,
    no_confusion_fn,
    number,
    params
    passes
    pattern,
    private,
    pub ap: Vec<(u32, u32)>,
    pub assoc: u8,
    pub axiom: bool,
    pub back: bool,
    pub below: Option<u32>,
    pub below_ty: Option<u32>,
    pub belows: Option<u32>,
    pub blocks: Vec<Block>,
    pub const NAMED: u32 = 1 << 31;
    pub determined: Vec<Option<How>>,
    pub diag: Option<u32>,
    pub discrete: Option<u32>,
    pub file: u32,
    pub fixity: Option<Fixity>,
    pub fn block_params(&self) -> u32 {
    pub fn lines_may_give(&self) -> impl Iterator<Item = (u32, u32)> {
    pub fn lines_may_give(all: impl Iterator<Item = Block>) -> impl Iterator<Item = (u32, u32)> {
    pub fn shared_with(&self, mine: &[Block]) -> Option<(u32, u32)> {
    pub fn to_the_last_named(all: &[Block]) -> (u32, u32) {
    pub instance: bool,
    pub instance: bool,
    pub is_set: Option<u32>,
    pub kappa: String,
    pub kernel: Kernel,
    pub kind: Kind,
    pub lends: Vec<Listed>,
    pub level: u32,
    pub level_bounds: Vec<(u32, Level)>,
    pub level_names: Vec<String>,
    pub level_names: Vec<String>,
    pub levels: u32,
    pub member: Item,
    pub name: String,
    pub name: String,
    pub name: String,
    pub no_confusion: Option<u32>,
    pub no_confusion_fn: Option<u32>,
    pub number: u32,
    pub params: u32,
    pub passes: Vec<Pass>,
    pub pattern: bool,
    pub private: bool,
    pub rec: Option<u32>,
    pub set: Vec<Member>,
    pub tails: Vec<(u32, Vec<(u32, u32)>)>,
    pub telescope: Vec<Option<Implicit>>,
    pub unfoldable: bool,
    pub way: Vec<String>,
    rec,
    Record(u32),
    Record,
    Same,
    Sealed(u32),
    Set,
    Set,
    set,
    Sort(Sort),
    Sort,
    Symbol(u32),
    Tactic(u32),
    Tactic,
    tails,
    telescope,
    Terms(Item),
    Unadmitted,
    unfoldable,
    }
    }
    }
    }
    }
    },
    },
#[derive(Clone, Copy, PartialEq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[derive(Clone, PartialEq, Debug)]
#[derive(Clone, PartialEq, Debug)]
#[derive(Clone, PartialEq, Debug, Default)]
#[derive(Clone, PartialEq, Eq, Debug)]
#[derive(Clone, PartialEq, Eq, Debug)]
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What the table knows of a global, beyond the kernel's item.
/// How an implicit place is determined (s4 §4.11). `None` in a row: it is not, or the place is explicit or an instance.
/// nearest first.
/// The arguments that a `use` line gives to the parameters of a module. A name that came through several such lines has one for each, the
/// The definitions derived for a sort (s6 §6.7), by id. `None` or absent: not derived.
/// What a row stands for in the kernel.
bytes_enum!(How { 0 ByArguments(a), 1 ByResult });
bytes_enum!(Kernel {
bytes_enum!(Kind {
bytes_enum!(Pass { 0 Levels(a), 1 Terms(a), 2 Same });
bytes_struct!(Block {
bytes_struct!(Derived {
bytes_struct!(Fixity { assoc, level });
bytes_struct!(Implicit { name, instance });
bytes_struct!(Listed { name, way, fixity });
bytes_struct!(Member {
bytes_struct!(Row {
impl Block {
impl Row {
pub enum How {
pub enum Kernel {
pub enum Kind {
pub enum Pass {
pub struct Block {
pub struct Derived {
pub struct Fixity {
pub struct Implicit {
pub struct Listed {
pub struct Member {
pub struct Row {
use crate::bytes::{bytes_enum, bytes_struct};
use crate::ids::{Con, Item, Level, Sort};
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
});
});
});
});
});
});
