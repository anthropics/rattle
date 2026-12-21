









                                && fits =>
                                && terms.len() == row.block_params() as usize
                            ((0..l).map(|p| self.m.level_param(p)).collect(), terms)
                            (l, Some(s)) => l.and_then(|l| self.level_at(l, &s.0)),
                            (levels.to_vec(), terms.iter().collect())
                            (Some(l), None) => Some(self.level(cx, l, at)?),
                            _ => None,
                            if d == self.m.def_id(it)
                            let (l, t) = self.shared_here(cx, line, all.unwrap_or_default());
                            let all = row.shared_with(&self.looks.around().blocks);
                            let levels = levels.map_or(&[][..], |it| self.m.terms.levels(it));
                            let levels = Some(lv.levels()).filter(|it| it.0 != 0);
                            let terms = self.block_parameters_for(cx, line, t, at)?;
                        (View::Call(d, lv, terms), Kernel::Def(it))
                        [_, Step::Terms(line), ..] => line,
                        [_] => g,
                        _ => return Err(CannotInfer::ArgumentsOfAnImportAreNotThere.at(at)),
                        _ => takes,
                        let item = Thing::Item(line);
                        let item = Thing::Item(line);
                        let l = match (l, &so_far) {
                        let most = MAX_WRITTEN;
                        let Some(l) = l else { return Ok(None) };
                        levels.push(l);
                        None => {
                        return Err(DependsOnUnadmitted::NotAdmitted { item }.at(at));
                        return Err(DependsOnUnadmitted::NotAdmitted { item }.at(at));
                        return Err(LevelTooLarge::BeyondTheBoundForWrittenLevels { most }.at(at));
                        return Ok(None);
                        Some(s) => s,
                        unreachable!("it is made so")
                        {
                        }
                        }
                        };
                    (it.shared.1, it.places) = (0, terms.len() as u32);
                    (levels, args.iter().map(value).collect())
                    (levels, Vec::new())
                    // (it may stand in a block further out than the one that was applied)
                    // (they are for the blocks of what takes them)
                    else {
                    for &l in &self.tree[written] {
                    if levels.iter().any(large) {
                    if self.m.terms.def(head).is_none() || under != row.block_params() {
                    it.leading = Leading::Passed(self.m.mk_tuple(terms));
                    let (head, args) = spine(self.m.terms, value);
                    let (levels, terms) = match so_far {
                    let (Some(levels), Some(terms)) = (levels.get(..takes.0), terms.get(..takes.1))
                    let (under, value) = self.m.terms.lams(body);
                    let (value, row) = (self.m.open(value), self.looks.row(takes));
                    let all = [its.shared_with(&its.blocks), row.shared_with(&row.blocks)];
                    let fits = its.shared_with(&row.blocks) == all[0].min(all[1]);
                    let its = self.looks.row(match self.tree[passes.fewest] {
                    let large = |&l: &Level| self.m.terms.level_constant(l) > MAX_WRITTEN;
                    let levels = own.iter().map(|&l| self.m.level_in(lv, l)).collect();
                    let lv = Lenv::new(self.m.levels(levels), cx.k.held());
                    let mut levels = Vec::new();
                    let own = own.map_or(&[][..], |ls| self.m.terms.levels(ls));
                    let own = self.m.terms.levels_at(head).filter(|ls| ls.0 != 0);
                    let row = self.looks.row(line);
                    let Some(body) = self.listed_by(line, cx.k.held()) else {
                    let takes = (row.level_names.len(), row.block_params() as usize);
                    let Text::Var(x) = self.tree[x] else {
                    let value = self.variable(cx, x, at)?.0.val;
                    let value = |&u| self.m.later_with(Scope::empty(lv), terms, u);
                    match (self.m.view(value), row.kernel) {
                    }
                    }
                    }
                    }
                    });
                    };
                    };
                    };
                    };
                (it.shared.0, it.levels) = (0, levels);
                // (what the place shares with the item is among them)
                Err(LevelTooLarge::BeyondTheBoundForWrittenLevels { most }.at(at))
                if gives_terms {
                let (a, b) = (self.level_at(a, params)?, self.level_at(b, params)?);
                let l = self.level_at(l, params)?;
                let most = MAX_WRITTEN;
                Ok(())
                return Err(CannotInfer::ArgumentsOfAnImportAreNotThere.at(at));
                self.listed_by(line, Held::NONE)
                self.m.level_max(a, b)
                self.raised(l, n)
                Step::Let(x, takes) => {
                Step::Levels(written) => {
                Step::Same => return Ok(None),
                Step::Terms(line) => {
                }
                }
                }
                }
            && row.lines_may_give().all(|may| may.1 as usize != it.1.len())
            (row.lines_may_give()).any(|it| it.0 == levels && (!gives_terms || it.1 == terms))
            [.., Step::Terms(line)] if may.any(|it| it != least) => {
            [Step::Let(_, takes)] => return Some(self.looks.row(takes).block_params()),
            _ => None,
            if let Some((_, at)) = self.first_unsolved(mark) {
            let (levels, terms) = (s.0.len() as u32, s.1.len() as u32);
            let item = Thing::Item(line);
            None => Ok(()),
            None if gives_terms => {
            return Err(DependsOnUnadmitted::NotAdmitted { item }.at(at));
            return None;
            self.horizon(mark, Ends::AnEntry(Ending::Text))?;
            self.levels_hold(mark)?;
            so_far = Some(match step {
            Some((levels, terms)) => {
            Written::Blank => return None,
            Written::Max(a, b) => {
            Written::Num(n) => self.m.level_nat(n),
            Written::Param(p) => *params.get(p as usize)?,
            Written::Plus(l, n) => {
            }
            }
            }
            }
            }
            }
            });
        &mut self,
        // (a line gives all the terms that the module takes)
        at: Place,
        cx: Cx,
        for &step in &self.tree[passes.fewest] {
        g: Item,
        if let (Some(&Step::Terms(line)), Some(it)) = (self.tree[passes.steps].last(), &found)
        if self.tree.marks(e).has(Marks::ARGUMENTS) {
        it: &mut Silent,
        let (row, gives_terms) = (self.looks.row(g), self.gives_terms(passes));
        let d = self.m.def_id(d);
        let fits = |s: &Passed| {
        let found = self.composed(cx, (g, passes), at)?;
        let Kernel::Def(d) = self.looks.row(line).kernel else {
        let last = self.tree[passes.steps].last();
        let least = may.next().unwrap_or(0);
        let listed = match self.tree[passes.fewest] {
        let mut may = self.looks.row(g).lines_may_give().map(|it| it.1);
        let mut so_far: Option<Passed> = None;
        let terms = |body| spine(self.m.terms, self.m.terms.lams(body).1).1.len() as u32;
        match found.filter(fits) {
        matches!(last, Some(Step::Terms(_) | Step::Let(..)))
        Ok(())
        Ok(so_far)
        passes: Passes,
        self.gives_terms(passes).then_some(())?;
        self.m.body_text(d, held)
        self.m.meter.probe();
        Some(listed.map_or(least, terms))
        Some(match self.tree[l] {
        {
        }
        }
        }
        }
        })
        };
        };
        };
    ) -> Res {
    /// A written level with these for its parameters.
    /// How many parameters of the item's blocks the lines give, if they give terms.
    /// None: the lines come to nothing.
    /// The lines give the terms that the module takes, and not its levels alone.
    /// The value of the `let` `e` has been read since `mark`. If it lists the arguments for a module, it determines them by itself, as a line does.
    fn composed(&mut self, cx: Cx, (g, passes): (Item, Passes), at: Place) -> Res<Option<Passed>> {
    fn level_at(&mut self, l: LevelId, params: &[Level]) -> Option<Level> {
    fn listed_by(&mut self, line: Item, held: Held) -> Option<Tm> {
    pub fn determined_if_it_lists_arguments(&mut self, e: TmId, mark: Mark) -> Res {
    pub fn gives_terms(&self, passes: Passes) -> bool {
    pub fn passed_by_lines(
    pub fn terms_given(&mut self, g: Item, passes: Passes) -> Option<u32> {
    }
    }
    }
    }
    }
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What a `use` line passes to a name for the parameters of its first blocks (s4 §4.12).
impl El<'_, '_> {
type Passed = (Vec<Level>, Vec<Val>);
use antt_tree::finding::{CannotInfer, DependsOnUnadmitted, LevelTooLarge, Thing};
use antt_tree::rows::Kernel;
use antt_tree::syntax::{Level as Written, LevelId, Marks, Passes, Step, Tm as Text, TmId};
use antt_tree::{Item, Place};
use antt_values::data::spine;
use antt_values::level::MAX_WRITTEN;
use antt_values::{Held, Lenv, Level, Scope, Tm, Val, View};
use crate::call::Leading;
use crate::head::Silent;
use crate::wait::{Ending, Ends, Mark};
use crate::{Cx, El, Res};
}
