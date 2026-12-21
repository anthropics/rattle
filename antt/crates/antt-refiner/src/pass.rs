// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a `use` line passes to a name for the parameters of its first blocks (s4 §4.12).

use crate::call::Leading;
use crate::head::Silent;
use crate::wait::{Ending, Ends, Mark};
use crate::{Cx, El, Res};
use antt_tree::finding::{CannotInfer, DependsOnUnadmitted, LevelTooLarge, Thing};
use antt_tree::rows::Kernel;
use antt_tree::syntax::{Level as Written, LevelId, Marks, Passes, Step, Tm as Text, TmId};
use antt_tree::{Item, Place};
use antt_values::data::spine;
use antt_values::level::MAX_WRITTEN;
use antt_values::{Held, Lenv, Level, Scope, Tm, Val, View};

type Passed = (Vec<Level>, Vec<Val>);

impl El<'_, '_> {
    /// The lines give the terms that the module takes, and not its levels alone.
    pub fn gives_terms(&self, passes: Passes) -> bool {
        let last = self.tree[passes.steps].last();
        matches!(last, Some(Step::Terms(_) | Step::Let(..)))
    }

    /// How many parameters of the item's blocks the lines give, if they give terms.
    pub fn terms_given(&mut self, g: Item, passes: Passes) -> Option<u32> {
        self.gives_terms(passes).then_some(())?;
        let mut may = self.looks.row(g).lines_may_give().map(|it| it.1);
        let least = may.next().unwrap_or(0);
        let listed = match self.tree[passes.fewest] {
            [.., Step::Terms(line)] if may.any(|it| it != least) => {
                self.listed_by(line, Held::NONE)
            }
            [Step::Let(_, takes)] => return Some(self.looks.row(takes).block_params()),
            _ => None,
        };
        let terms = |body| spine(self.m.terms, self.m.terms.lams(body).1).1.len() as u32;
        Some(listed.map_or(least, terms))
    }

    /// The value of the `let` `e` has been read since `mark`. If it lists the arguments for a module, it determines them by itself, as a line does.
    pub fn determined_if_it_lists_arguments(&mut self, e: TmId, mark: Mark) -> Res {
        if self.tree.marks(e).has(Marks::ARGUMENTS) {
            self.horizon(mark, Ends::AnEntry(Ending::Text))?;
            self.levels_hold(mark)?;
            if let Some((_, at)) = self.first_unsolved(mark) {
                return Err(CannotInfer::ArgumentsOfAnImportAreNotThere.at(at));
            }
        }
        Ok(())
    }

    fn listed_by(&mut self, line: Item, held: Held) -> Option<Tm> {
        let Kernel::Def(d) = self.looks.row(line).kernel else {
            return None;
        };
        let d = self.m.def_id(d);
        self.m.body_text(d, held)
    }

    pub fn passed_by_lines(
        &mut self,
        cx: Cx,
        g: Item,
        passes: Passes,
        it: &mut Silent,
        at: Place,
    ) -> Res {
        let (row, gives_terms) = (self.looks.row(g), self.gives_terms(passes));
        let fits = |s: &Passed| {
            let (levels, terms) = (s.0.len() as u32, s.1.len() as u32);
            (row.lines_may_give()).any(|it| it.0 == levels && (!gives_terms || it.1 == terms))
        };
        let found = self.composed(cx, (g, passes), at)?;
        // (a line gives all the terms that the module takes)
        if let (Some(&Step::Terms(line)), Some(it)) = (self.tree[passes.steps].last(), &found)
            && row.lines_may_give().all(|may| may.1 as usize != it.1.len())
        {
            let item = Thing::Item(line);
            return Err(DependsOnUnadmitted::NotAdmitted { item }.at(at));
        }
        match found.filter(fits) {
            None if gives_terms => {
                let most = MAX_WRITTEN;
                Err(LevelTooLarge::BeyondTheBoundForWrittenLevels { most }.at(at))
            }
            None => Ok(()),
            Some((levels, terms)) => {
                // (what the place shares with the item is among them)
                (it.shared.0, it.levels) = (0, levels);
                if gives_terms {
                    (it.shared.1, it.places) = (0, terms.len() as u32);
                    it.leading = Leading::Passed(self.m.mk_tuple(terms));
                }
                Ok(())
            }
        }
    }

    /// None: the lines come to nothing.
    fn composed(&mut self, cx: Cx, (g, passes): (Item, Passes), at: Place) -> Res<Option<Passed>> {
        let mut so_far: Option<Passed> = None;
        for &step in &self.tree[passes.fewest] {
