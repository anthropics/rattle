// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a name stands for at the head of a call (s4 §4.2, §4.11, §4.12; s6 §6.7).

use crate::call::{Const, Head, Infers, Leading, Prefix};
use crate::fit::LevelArgs;
use crate::rules::of_a_term;
use crate::told::sym;
use crate::{Cx, El, Named, Out, Res};
use antt_tree::finding::parts::Unleveled;
use antt_tree::finding::{
    Aside, CannotInfer, DependsOnUnadmitted, LevelOrigin, Matter, NotASignature,
    NotStrictlyPositive, NotYetSupported, RewriteNeedsPath, Scope, Thing, TypeMismatch,
    Unsupported,
};
use antt_tree::ids::{Ref, Table};
use antt_tree::rows::{Block, How, Kernel, Kind, Row};
use antt_tree::syntax::{
    Arg, ArgKind, DeclId, Derived, LevelId, List, Passes, Tm as Text, TmId, Var,
};
use antt_tree::{Finding, Item, Place};
use antt_values::hash::Map;
use antt_values::{DefId, Held, Level, Name, Node, Tm, Val};

#[derive(Default)]
pub struct State {
    known: Map<Item, Known>,
    /// of each text; 0 until it is asked
    infers: Vec<u8>,
    chooses: Vec<Option<bool>>,
    /// the parameters of the blocks around
    blocks: Vec<Var>,
    /// their types leave something for each declaration to decide
    pub left_open: bool,
    /// for each of them: more than a level was open when it had been read
    pub of_no_known_type: Vec<bool>,
}

impl State {
    pub fn again(mut self) -> State {
        self.infers.clear();
        State {
            known: crate::drive::emptied(self.known),
            infers: self.infers,
            ..State::default()
        }
    }
}

/// What a call needs of an item.
#[derive(Clone, Copy)]
struct Known {
    what: Const,
    ty: Tm,
    levels: u32,
    bounded: bool,
    /// the levels and parameters of the blocks that the group shares with it
    shared: (u32, u32),
    skeleton: u32,
    /// what a use from inside all its blocks stands for: its body, under their parameters
    twin: Option<Tm>,
    /// of a use that writes no level, in the group's blocks
    bare: Option<LevelArgs>,
}

/// What a use of a name passes without writing it.
pub struct Silent {
    /// the levels and parameters of shared blocks
    pub shared: (u32, u32),
    /// further levels
    pub levels: Vec<Level>,
    pub leading: Leading,
    /// how many places of the telescope that fills
    pub places: u32,
}

impl El<'_, '_> {
    fn known(&mut self, g: Item, at: Place) -> Res<Known> {
        if let Some(&known) = self.calls.heads.known.get(&g) {
            return Ok(known);
        }
        let (row, none) = (self.looks.row(g), antt_values::Levels::NONE);
        let what = match row.kernel {
            Kernel::Def(d) | Kernel::Sealed(d) | Kernel::Field(d) => Const::Def(self.m.def_id(d)),
            Kernel::Sort(s) => Const::Data(self.m.data_id(s.data), s.sort),
            Kernel::Record(r) => Const::Record(self.m.record_id(r)),
            Kernel::Set => {
                let ruleset = Thing::Item(g);
                return Err(RewriteNeedsPath::RulesetAsATerm { ruleset }.at(at));
            }
            Kernel::Tactic(_) => {
                let tactic = Thing::Item(g);
                return Err(CannotInfer::TacticAsATerm { tactic }.at(at));
            }
            Kernel::Unadmitted => {
                let item = Thing::Item(g);
                return Err(DependsOnUnadmitted::NotAdmitted { item }.at(at));
            }
            Kernel::Con(_) | Kernel::Symbol(_) => {
                return Err(Finding::internal(
                    at,
                    "a global name stands for a constructor or a symbol",
                ));
            }
        };
        let ty = match what {
            Const::Def(d) => self.m.type_text(d),
            Const::Data(d, sort) => self.m.data(d).info().sorts[sort as usize].former_ty,
            Const::Record(r) => {
                let node = self.m.reference(Node::Record(r, none));
                self.m.type_of_reference(node).expect("a record's type")
            }
            _ => unreachable!(),
        };
        let shared = row.shared_with(&self.looks.around().blocks);
        let shared = shared.unwrap_or_default();
        let known = Known {
            what,
            ty,
            levels: row.level_names.len() as u32,
            bounded: !self.bounds_of(g).is_empty(),
            shared,
            skeleton: self.skeleton_of_row(g, 0),
            twin: self.twin_of(row, shared.1),
            bare: None,
        };
        self.calls.heads.known.insert(g, known);
        Ok(known)
    }

    /// A use of `g` has `d` at its head: itself, or its twin, which takes so many arguments in place of so many parameters.
    pub fn cited_by(&mut self, g: Item, d: DefId) -> Option<[usize; 2]> {
        let known = self.calls.heads.known.get(&g)?;
        let twin = known
            .twin
            .map(|it| antt_values::data::spine(self.m.terms, it));
        match twin.filter(|it| self.m.terms.def(it.0).is_some_and(|it| it.0 == d)) {
            Some((_, kept)) => Some([known.shared.1 as usize, kept.len()]),
            None => matches!(known.what, Const::Def(it) if it == d).then_some([0; 2]),
        }
    }

    /// The call of its twin that the body of an abbreviation is, if it leaves some of its blocks' parameters unused.
    fn twin_of(&mut self, row: &Row, shared: u32) -> Option<Tm> {
        let Kernel::Def(wire) = row.kernel else {
            return None;
        };
        let mine = &self.looks.around().blocks;
        let inside = |(a, b): (&Block, &Block)| (a.file, a.number) == (b.file, b.number);
        let all = row.blocks.len() <= mine.len() && row.blocks.iter().zip(mine).all(inside);
        if shared == 0 || !all || row.axiom {
            return None;
        }
        let name = self.looks.name_of(Ref(Table::Def, wire));
        self.looks
            .name_taken(&antt_tree::names::Made::Abbrev.below(name))
            .then_some(())?;
        let d = self.m.def_id(wire);
        let body = self.m.body_text(d, Held::NONE)?;
        (0..shared).try_fold(body, |t, _| match self.m.node(t) {
            Node::Lam(_, body) => Some(body),
            _ => None,
        })
    }

    /// The name as a use of it stands here, if it has a twin: itself, the parameters that it is passed, and the call of the twin.
    pub fn twin_here(&mut self, name: TmId) -> Option<(DefId, usize, Tm)> {
        let Text::Global(g, passes) = self.tree[name] else {
            return None;
        };
        let row = self.looks.row(g);
        let shared = row.shared_with(&self.looks.around().blocks)?.1;
        let call = (passes.steps.is_empty()).then(|| self.twin_of(row, shared))??;
        let Kernel::Def(wire) = row.kernel else {
            return None;
        };
        Some((self.m.def_id(wire), shared as usize, call))
    }

    /// From this place on there is an implicit one that no look-up fills.
    pub fn may_leave_out(&self, skeleton: u32) -> bool {
        self.places(skeleton).flatten().any(|it| !it.instance)
    }

    /// What a use here passes without writing it. `passes`: none for a use from outside the blocks.
    pub fn passed_silently(
        &mut self,
        cx: Cx,
        g: Item,
        all: (u32, u32),
        passes: Option<Passes>,
        at: Place,
    ) -> Res<Silent> {
        let shared = match passes {
            None => (0, 0),
            Some(_) => self.shared_here(cx, g, all),
        };
        let mut it = Silent {
            shared,
            levels: Vec::new(),
            leading: Leading::Blocks(shared.1),
            places: shared.1,
        };
        if let Some(passes) = passes.filter(|p| !p.steps.is_empty()) {
            self.passed_by_lines(cx, g, passes, &mut it, at)?;
        }
        Ok(it)
    }

    /// The levels and parameters of the blocks that this place shares with the item; `all`: of the group's.
    pub fn shared_here(&mut self, cx: Cx, g: Item, all: (u32, u32)) -> (u32, u32) {
        match self.ambient(cx).header {
            k @ 1.. if all != (0, 0) => {
                let around = &self.looks.around().blocks[..k as usize - 1];
                self.looks.row(g).shared_with(around).unwrap_or_default()
            }
            _ => all,
        }
    }

    pub fn set_block_parameters(&mut self, params: Vec<Var>) {
        self.calls.heads.blocks = params;
    }

    pub fn block_parameter(&mut self, cx: Cx, k: usize, at: Place) -> Res<(Out, Val)> {
        if self.calls.heads.blocks.is_empty() {
            let tree = self.tree;
            let binders = tree[tree.blocks].iter().flat_map(|b| &tree[b.params]);
            self.calls.heads.blocks = binders.flat_map(|b| &tree[b.vars]).copied().collect();
        }
        let mut named = self.named(cx, self.calls.heads.blocks[k]);
        while let Some(Named::Subject(case)) = named {
            named = Some(self.matches.outside(case));
        }
        self.as_named(cx, named, at)
    }

    /// The value of block parameter `k` where `dom` is wanted, which may decide what the blocks have left open.
    pub fn block_parameter_at(&mut self, cx: Cx, k: usize, dom: Val, at: Place) -> Res<Val> {
        let it = self.block_parameter(cx, k, at)?;
        if !self.calls.heads.left_open {
            return Ok(it.0.val);
        }
        Ok(self.as_block_parameter(cx, k, it, dom, at)?.val)
    }

    /// Block parameter `k`, which is `it`, at the type `dom`.
    pub fn as_block_parameter(
        &mut self,
        cx: Cx,
        k: usize,
        it: (Out, Val),
        dom: Val,
        at: Place,
    ) -> Res<Out> {
        let met = self.guarded(cx, dom, at, |el| el.meet_or(cx, at, it, dom, of_a_term));
        met.map_err(|no| match no.matter {
            Matter::TypeMismatch(TypeMismatch::OfATerm { .. }) => {
                no.aside(Aside::OfABlocksParameter(self.calls.heads.blocks[k]))
            }
            _ => no,
        })
    }

    /// The first `n` block parameters, as the item takes them.
    pub fn block_parameters_for(&mut self, cx: Cx, g: Item, n: u32, at: Place) -> Res<Vec<Val>> {
        let mut ty = match self.calls.heads.left_open {
            true if self.looks.row(g).kernel != Kernel::Unadmitted => {
                let text = self.known(g, at)?.ty;
                self.m.closed(cx.k.env.lv, text)
            }
            _ => Val::NONE,
        };
        let each = |k| {
            let Some(pi) = ty.some().map(|ty| self.m.former(ty)) else {
                return Ok(self.block_parameter(cx, k, at)?.0.val);
            };
            let dom = self.m.pi_dom(pi);
            let x = self.block_parameter_at(cx, k, dom, at)?;
            ty = self.m.pi_cod(pi, x);
            Ok(x)
        };
        (0..n as usize).map(each).collect()
    }

    /// A written variable, with its value and type.
    pub fn variable(&mut self, cx: Cx, x: Var, at: Place) -> Res<(Out, Val)> {
        let mut named = self.named(cx, x);
        while let Some(Named::Subject(case)) = named {
            named = Some(self.subject_named(cx, case, at)?);
        }
        self.as_named(cx, named, at)
    }

    fn as_named(&mut self, cx: Cx, named: Option<Named>, at: Place) -> Res<(Out, Val)> {
        match named {
            Some(Named::Level(l)) => match self.at_level(cx, l) {
                (Out { val: Val::DEAD, .. }, Val::STAR) => {
                    Err(NotASignature::RecursiveFieldInAnExternalArgument.at(at))
                }
                found => Ok(found),
            },
            Some(it) if let Some([tm, ty]) = it.written(self.m, cx.k) => {
                let val = self.m.later_in(tm.cx.env, tm.tm);
                let (ty, tm) = (self.m.eval_in(ty.cx.env, ty.tm), self.m.weaken(tm, cx.k));
                Ok((Out { tm, val }, ty))
            }
            _ => Err(NotStrictlyPositive::TypeOfAFieldMentionsTheDeclaration.at(at)),
        }
    }

    /// The entry of this level.
    pub fn at_level(&mut self, cx: Cx, level: u32) -> (Out, Val) {
        let tm = self.m.out().var(cx.index(level));
        let val = self.m.value_at(cx.k, level);
        (Out { tm, val }, self.m.type_at(cx.k, level))
    }

    /// Takes the level arguments off the front.
    fn written_levels(&self, args: &mut List<Arg>) -> Option<List<LevelId>> {
        let ArgKind::Levels(levels) = self.tree[*args].first()?.kind else {
            return None;
        };
        *args = args.skip(1);
        Some(levels)
    }

    /// The levels of the item `g`, which takes `all`: the given ones, then what is written or unknown.
    fn level_args(
        &mut self,
        cx: Cx,
        (g, all, bounded): (Item, u32, bool),
        given: &Silent,
        written: Option<List<LevelId>>,
        at: Place,
    ) -> Res<LevelArgs> {
        let takes = all - given.shared.0 - given.levels.len() as u32;
        if let Some(written) = written.filter(|w| w.len() as u32 != takes) {
            let (of, given) = (Thing::Item(g), written.len() as u32);
            return Err(TypeMismatch::WrongNumberOfLevelArguments { of, takes, given }.at(at));
        }
        let (mut levels, mut left_out) = (Vec::new(), 0);
        for k in 0..all {
            let made = self.m.blanks_made();
            let l = match (
                k.checked_sub(given.shared.0),
                k.checked_sub(all - takes),
                written,
            ) {
                (None, ..) => self.m.level_param(k),
                (Some(j), None, _) => given.levels[j as usize],
                (_, Some(j), Some(w)) => self.level(cx, self.tree[w][j as usize], at)?,
                _ => {
                    left_out += 1;
                    levels.push(self.m.level_nat(0));
                    continue;
                }
            };
            let new = made != self.m.blanks_made();
            levels.push(if bounded {
                self.joined(g, &levels, l, new)
            } else {
                l
            });
        }
        let all = self.m.levels(&levels);
        let derived = false;
        Ok(LevelArgs {
            all,
            left_out,
            bounded,
            derived,
        })
    }

    /// The level arguments where the text writes none and no line passes any.
    pub fn levels_left_out(
        &mut self,
        cx: Cx,
        g: Item,
        all: u32,
        shared: (u32, u32),
        at: Place,
    ) -> Res<LevelArgs> {
        if all == 0 {
            return Ok(LevelArgs::NONE);
        }
        let (levels, leading, places) = (Vec::new(), Leading::Blocks(shared.1), shared.1);
        let given = Silent {
            shared,
            levels,
            leading,
            places,
        };
        let bounded = !self.bounds_of(g).is_empty();
        self.level_args(cx, (g, all, bounded), &given, None, at)
    }

    /// The bounds of the level parameters that the item takes; a member's are those of its type.
    fn bounds_of(&self, g: Item) -> &[(u32, antt_tree::ids::Level)] {
