// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `use` and `mod` lines (docs/packaging.md §1).

use super::*;

impl<'a, 't> Scoper<'a, 't> {
    /// `mod B`: the child's name is a row of this module's table, so nothing else here may have its spelling.
    /// (That the child's file is there is the session's to see.)
    /// Never inlined: its one caller is [`Self::block_decls`], whose frame is on the stack once for each level of a nest of blocks, and what this function's refusals are made of would lie
    /// in that frame.
    #[inline(never)]
    pub(super) fn mod_decl(&mut self, name: TokIx, public: bool) -> SResult<()> {
        let child = Unmarked::of(self.text(name));
        let text = child.characters();
        // (a segment of a module's name, which is held to less than a name that stands in a term: it is written
        // before a dot alone)
        if let Err(why) = crate::project::check_module_segment(text) {
            return self.err(self.span(name), why);
        }
        if self.children_named.contains(text) {
            return self.err(
                self.span(name),
                format!("`mod {}` is written twice", crate::names::written(text)),
            );
        }
        // (a `use` line above that brings this very child under its own name is the same thing under the same name)
        let own = self.module_name.as_deref().map(|m| format!("{m}.{text}"));
        let own = own.map(|own| self.mounted_as(&own).map_or(own, |it| it.1.clone()));
        if let Some(made_by) = self.row_spelled_for(RowFor::ModLine(&child), own.as_deref()) {
            return self.finds_cold(self.span(name), |_| {
                crate::matter::scope::Finding::AlreadyANameOfThisModule {
                    name: Self::name_spelling(text),
                    made_by,
                    wanted_for: crate::matter::scope::WantedFor::AModLine,
                }
            });
        }
        if let Some((_, why)) = self.absent.iter().find(|(a, _)| a == text) {
            let here = self.module_name.as_deref().unwrap_or("…");
            return self.err(
                self.span(name),
                // (the two names as a text writes them; the file's as the folder has it)
                format!(
                    "module `{}`: {why}. `mod {}` declares the child whose text stands in this module's folder, as `{text}.antt` or `{text}/Lib.antt` (the folder is named after this file; a `Lib.antt` lies in it)",
                    crate::names::written(&self.mounts.written(&format!("{here}.{text}"))),
                    crate::names::written(text)
                ),
            );
        }
        self.children.push((name, public));
        self.children_named.insert(text.to_string());
        Ok(())
    }

    /// What makes `name` a row of this module's table already, if something in the header does: a `use` line or a
    /// `mod` line. A `use` of the module `but` under its own child's name is passed over: it is the same thing
    /// under the same name.
    pub(super) fn row_spelled(
        &self,
        name: &str,
        but: Option<&str>,
    ) -> Option<crate::matter::scope::MadeARow> {
        self.row_spelled_for(RowFor::Declaration(name), but)
    }

    /// The children that the `mod` lines read so far declare.
    pub(super) fn declared_children(&self) -> impl Iterator<Item = Unmarked<'_>> {
        (self.children.iter()).map(|(c, _)| Unmarked::of(self.text(*c)))
    }

    /// [`Self::row_spelled`], by what the row is to be made for ([`RowFor`]).
    pub(super) fn row_spelled_for(
        &self,
        row_for: RowFor<'_>,
        but: Option<&str>,
    ) -> Option<crate::matter::scope::MadeARow> {
        use crate::matter::scope::MadeARow;
        let an_item_has_it = |item: &str| match row_for {
            RowFor::Declaration(name) | RowFor::Definition(name) => item == name,
            RowFor::ModLine(name) => takes_the_name(item, name),
            RowFor::ModuleBrought(_) => false,
        };
        let a_module_has_it = |module: &Unmarked<'_>| match row_for {
            RowFor::Declaration(name) | RowFor::Definition(name) => takes_the_name(name, module),
            RowFor::ModLine(name) | RowFor::ModuleBrought(name) => name == module,
        };
        if self.rows().any(|r| an_item_has_it(&r.spelling)) {
            return Some(MadeARow::AUseLineBringsIt);
        }
        let at_the_top = self.frames.join_the_file();
        // (a line can bring no other module under a child's name; a child that is given can come with the text as it was, and stays refused)
        if matches!(row_for, RowFor::Definition(_))
            && at_the_top
            && self.declared_children().any(|c| a_module_has_it(&c))
            && !self.some_given_child(a_module_has_it)
        {
            return None;
        }
        if let Some(row) = (self.module_rows()).find(|r| a_module_has_it(&r.spelling))
            && but != Some(row.table.module.as_str())
        {
            return Some(match self.holds_the_block(&row.table) {
                true => MadeARow::ANamedBlock,
                false => MadeARow::AUseLineBringsAModuleUnderIt,
            });
        }
        if self.in_a_named_block() {
            return None;
        }
        if let RowFor::ModuleBrought(name) = row_for {
            self.a_line_brings(name);
        }
        let own_child = |c: &Unmarked<'_>| {
            (self.module_name.as_deref()).is_some_and(|m| {
                but.and_then(|b| b.strip_prefix(m)?.strip_prefix('.')) == Some(c.characters())
                    || (self.mounted_as(&format!("{m}.{c}"))).is_some_and(|it| Some(&*it.1) == but)
            })
        };
        // (a `mod` line that is written twice is told so by [`Self::mod_decl`])
        if matches!(row_for, RowFor::ModLine(_)) {
            return None;
        }
        // TODO: a type beside a child of its name
        if !matches!(row_for, RowFor::Definition(_))
            && (self.declared_children()).any(|c| a_module_has_it(&c) && !own_child(&c))
        {
            return Some(MadeARow::AModLineDeclaresAChild);
        }
        if self.some_given_child(|c| a_module_has_it(c) && !own_child(c)) {
            return Some(MadeARow::TheLibraryHasAChild);
        }
        None
    }

    /// Whether the loader has made a module available under `path`, a beginning of the path of `leaf`. That is a module's own name, or a way that goes down by `mod` lines from a row which
    /// denotes a module. The loader found such a way in the modules' headers: it counts only if their tables lead to the same module.
    fn leads_to_a_module(&self, path: &str, leaf: &Leaf<'_>) -> bool {
        let module = match self.available.get(path) {
            None => return false,
            Some(Ok(table)) if table.module == path => return true,
            Some(found) => found.as_ref().ok().map(|table| &table.module),
        };
        let (mut here, mut table): (String, Option<Arc<ModuleExports>>) = Default::default();
        let (mut end, mut by_a_row, mut by_rows) = (0, [false; 2], false);
        for name in path.split('.') {
            end += name.len();
            let row =
                (table.as_ref()).and_then(|t| self.asked.module_named(t, &Unmarked::of(name)));
            by_a_row = [by_a_row[1], row.is_some()];
            by_rows |= row.is_some();
            (here, table) = match row {
                Some(row) => (
                    row.table.module.clone(),
                    Some(self.as_this_file_sees(&row.table)),
                ),
                None => {
                    let below = format!("{here}{}{name}", if here.is_empty() { "" } else { "." });
                    let below = self.mounted_as(&below).map_or(below, |it| it.1.clone());
                    let had = self
                        .available
                        .get(&path[..end])
                        .and_then(|had| had.clone().ok());
                    let had = had.filter(|table| table.module == below);
                    (below, had)
                }
            };
            if table.is_some() {
                self.asked.led_into(&here, leaf.at);
            }
            end += 1;
        }
        // (Syntax is not taken through a row. Right behind a row the last name may be a member of an item of the row's spelling.)
        let all = path == Unmarked::of(leaf.whole).characters();
        let held_back = all && by_a_row[0] && leaf.form != Some(LeafForm::Module);
        // (a host may hand a table over under a name of its own)
        let by_itself =
            || !(path.match_indices('.')).any(|(dot, _)| self.available.contains_key(&path[..dot]));
        match module {
            _ if here == path => module.is_none() || by_itself(),
            _ => {
                !(held_back || leaf.syntax && by_rows)
                    && module.is_none_or(|module| here == *module)
            }
        }
    }

    /// The table of the module of which a row shows `shown`, as this file sees it: who may see a name goes by where the reader stands, whatever the path.
    pub(super) fn as_this_file_sees(&self, shown: &Arc<ModuleExports>) -> Arc<ModuleExports> {
        if let Some(here) = self.view_of_a_block(shown) {
            return here;
        }
        match self.available.get(shown.home()) {
            Some(Ok(own_view)) if self.sees_the_whole_of(shown.home()) => {
                match shown.block_path() {
                    Some(path) => Arc::clone(own_view.block(path, true).unwrap_or(shown)),
                    None => Arc::clone(own_view),
                }
            }
            _ => Arc::clone(shown),
        }
    }

    /// What a name that is taken from `row` of `table` passes. A constructor gets its arguments from its type.
    pub(super) fn levels_passed(&self, table: &ModuleExports, row: &Import) -> Passes {
        match self.is_a_constructor(row.global) {
            true => Passes::default(),
            false => table.passes(row),
        }
    }

    #[expect(
        clippy::disallowed_methods,
        reason = "the id is of a row that a line asked a table for"
    )]
    pub(super) fn is_a_constructor(&self, g: GlobalId) -> bool {
        let said = self.globals.looks().as_its_table_says();
        said.data_type_of(g).is_some()
    }

    /// `passes`, unless it needs the parameters of a module on the way to `name`, at `at`, which was not applied.
    pub(super) fn all_given(&self, passes: Passes, (name, at): (&str, Span)) -> SResult<Passes> {
        match passes.all_given() || self.brings_nothing {
            true => Ok(passes),
            false => self.finds_cold(at, |_| {
                crate::matter::scope::Finding::PassedOnAtLevelsThatAreNotGiven {
                    name: Self::as_it_is_kept(name),
                }
            }),
        }
    }

    /// `table`, taken at `levels`.
    pub(super) fn taken_at(&self, table: Arc<ModuleExports>, levels: Passes) -> Arc<ModuleExports> {
        // (a row for a block hands on what its table is given, and has not marked the block's own rows)
        if table.taken_at == levels && (table.block_in == 0 || !levels.is_same()) {
            return table;
        }
        let table = self.view_of_a_block(&table).unwrap_or(table);
        if self.holds_the_block(&table) && table.taken_at == levels {
            return table;
        }
        let mut views = self.views.borrow_mut();
        let made = |(of, view): &&(Arc<ModuleExports>, Arc<ModuleExports>)| {
            Arc::ptr_eq(of, &table) && view.taken_at == levels
        };
        if let Some((_, view)) = views.iter().find(made) {
            return Arc::clone(view);
        }
        let own = |g| self.globals.file_of(g) == table.file;
        // (`==` passes over `Passes::fewest`, which only steps that give terms have)
        let kept = levels.rows().next().is_none();
        let view = match kept {
            true => table.kept_at(levels, &own),
            false => Arc::new(table.at(levels, &own)),
        };
        views.push((table, Arc::clone(&view)));
        view
    }

    /// `seen`, the table of the module that `row` of `from` denotes, at the levels at which that row takes it.
    pub(super) fn behind_the_row(
        &self,
        from: &ModuleExports,
        row: &ModuleRow,
        seen: Arc<ModuleExports>,
    ) -> Arc<ModuleExports> {
        self.behind_the_terms_of(from, self.taken_at(seen, from.takes_the_module_at(row)))
    }

    /// `table`, to which a path goes on from the table `from`. If that was given terms, and this one takes terms and gets none, its names want them.
    pub(super) fn behind_the_terms_of(
        &self,
        from: &ModuleExports,
        table: Arc<ModuleExports>,
    ) -> Arc<ModuleExports> {
        let given = from.taken_at.rows().next().is_some() || from.wants_its_terms();
        match given && table.taken_at.is_empty() && self.asked.has_a_row(&table, PARAMETERS) {
            true => self.taken_at(table, Passes::wanting()),
            false => table,
        }
    }

    /// `table`, to which the first `names` names of the line's path lead: taken at the line's levels, if it is the module that the line applies.
    fn as_applied(
        &self,
        i: &ImportWords<'_>,
        names: usize,
        table: Arc<ModuleExports>,
    ) -> SResult<Arc<ModuleExports>> {
        let mut here = i.applied.iter().filter(|it| it.names == names);
        let Some(applied) = here.next() else {
            return Ok(table);
        };
        applied.owed.set(false);
        let table = (here.next().into_iter()).try_fold(table, |table, it| {
            self.applied_to(table, it.levels.clone(), it.at)
        })?;
        self.applied_to(table, applied.levels.clone(), applied.at)
    }

    /// `table`, to which the line whose path stands at `at` gives `passes`.
    pub(super) fn applied_to(
        &self,
        table: Arc<ModuleExports>,
        passes: Passes,
        at: Span,
    ) -> SResult<Arc<ModuleExports>> {
        use crate::matter::scope::Finding;
        use antt_terms::level::{Level, LevelParam};
        // (what the place shares with a block comes first)
        let shared = self.shared_with_a_block(&table, passes.gives_terms(), at)?;
        let takes = self.asked.takes(&table) - shared.unwrap_or(0);
        let (given, module) = (passes.levels().len(), || self.module_had(&table));
        if shared.is_none() && !table.taken_at.is_empty() && !table.wants_its_terms() {
            let module = module();
            return self.finds(at, Finding::ModuleIsAppliedAlready { module });
        }
        if passes.is_same() {
            let line = |table: &ModuleExports| {
                let terms = self.asked.named(table, PARAMETERS);
                (self.asked.takes(table), terms.first().map(|it| it.global))
            };
            let first = self.parameters_of.get_or_init(|| Arc::clone(&table));
            if line(first) != line(&table) {
                let (module, first) = (module(), self.module_had(first));
                return self.finds(at, Finding::TwoDotsForOtherParameters { module, first });
            }
        } else if takes as usize != given && !passes.gives_terms() {
            let module = module();
            let finding = Finding::WrongNumberOfLevelsForAModule {
                module,
                takes: takes as usize,
                given,
            };
            return self.finds(at, finding);
        }
        let before = (0..shared.unwrap_or(0)).map(|k| Some(Level::param(LevelParam(k), 0)));
        Ok(match (shared, passes.gives_terms()) {
            (Some(_), false) if given == 0 => table,
            (Some(_), false) => {
                let all = before.chain(passes.levels().iter().cloned());
                self.taken_at(table, Passes::new(all.collect()))
            }
            _ => self.taken_at(table, passes),
        })
    }

    /// The modules that are applied on the path of `leaf`, of the line `u`: by that line, and by the lines that bring the name with which the path begins. `None`: one of them gives terms.
    fn applied_on_the_way(
        &mut self,
        u: &cst::UseDecl,
        leaf: &cst::UseLeaf,
    ) -> SResult<Option<Vec<Applied>>> {
        let leaves = Arc::clone(self.leaves_by_name.get_or_init(|| {
            let mut by_name = LeavesByName::default();
            let any = self.whole.use_lines().any(|line| line.applied.is_some());
            for line in self.whole.use_lines().filter(|_| any) {
                for it in line.leaves(false, false) {
                    let name = self.text(it.local()).rsplit('.').next().unwrap_or_default();
                    by_name.entry(name).or_default().push((line, it));
                }
            }
            by_name.into()
        }));
        let (own, mut u, mut leaf, mut applied) = (u, u, leaf, Vec::new());
        // (the bound ends a circle of lines; a name may be passed twice, as an item's and as a module's)
        for _ in 0..=2 * leaves.len() {
            let first = u.tree.span_tokens().0;
            let (whole, _, settled) = self.path_from_a_library_on(leaf);
            if let Some(it) = &u.applied {
                let Some(levels) = &it.levels else {
                    return Ok(None);
                };
                let names = |path: &str| path.split('.').count();
                let behind = names(&leaf.whole(self.src, self.toks)) - names(self.text(first));
                let levels = levels.iter().map(|l| self.level_to_pass(l).map(Some));
                let levels = Passes::new(levels.collect::<SResult<_>>()?);
                applied.push(Applied {
                    names: names(&whole).saturating_sub(behind),
                    levels: it.rest.map_or(levels, |_| Passes::same()),
                    at: self.span(first),
                    owed: std::ptr::eq(u, own).into(),
                });
            }
            if !self.heads.contains_key(&self.span(leaf.path)) {
                break;
            }
            // (a module and an item may share the name: the path goes through one of them)
            let brings = |(_, it): &&(_, cst::UseLeaf)| {
                it.path != leaf.path && it.groups.is_empty() == (settled > 0)
            };
            let named = leaves.get(antt_text::show::first_name(self.text(first)));
            let Some((line, it)) = named.into_iter().flatten().find(brings) else {
                break;
            };
            (u, leaf) = (line, it);
        }
        Ok(Some(applied))
    }

    /// A level of `(a.b {ℓ̄})`, over the level parameters of the file's `module` line, or among declarations of the blocks around.
    pub(super) fn level_to_pass(&mut self, l: &cst::Level) -> SResult<antt_terms::level::Level> {
        self.level_over(l, usize::MAX)
    }

    /// [`Self::level_to_pass`], over the first `most` parameters. One with a bound stands for its join with it.
    fn level_over(&mut self, l: &cst::Level, most: usize) -> SResult<antt_terms::level::Level> {
        use crate::matter::scope::Finding;
        use antt_terms::level::Level;
        let number = |t: TokIx| match self.toks.kind(t) {
            TokKind::Numeral(n) => n,
            _ => unreachable!("the parser admits only numerals here"),
        };
        // (`ℓ + m + n …` may be longer than the stack is deep)
        let (mut base, mut up) = (l, Some(0u32));
        while let cst::Level::Plus(a, _, n) = base {
            (base, up) = (a, up.and_then(|up| up.checked_add(number(*n))));
        }
        let at = self.span(cst::level_toks(base).0);
        self.probe(at)?;
        let level = match base {
            cst::Level::Num(t) => Level::constant(number(*t)),
            cst::Level::Var(t) if !self.is_name_tok(*t) => {
                return self.finds(at, Finding::BlankLevelForAModule);
            }
            cst::Level::Var(t) => {
                let declared = match self.in_the_body {
                    true => &self.levels[..],
                    false => self.levels_of_the_module_line(),
                };
                let Some(k) =
                    (declared.iter().take(most)).position(|it| self.text(*it) == self.text(*t))
                else {
                    let name = self.named_at(*t);
                    return self.finds(at, Finding::NoLevelOfTheModuleLine { name });
                };
                let site = self.site(self.span(declared[k]));
                let its = declared[k];
                self.record(at, site, ResKind::LevelParam);
                self.with_its_bound(its, k)?
            }
            cst::Level::Max(a, _, b) => self.level_over(a, most)?.max(&self.level_over(b, most)?),
            cst::Level::Paren { inner, .. } => self.level_over(inner, most)?,
            cst::Level::Plus(..) => unreachable!("gone through above"),
        };
        match up.and_then(|up| level.plus(up)).filter(Level::is_small) {
            Some(level) => Ok(level),
            None => self.finds(at, Finding::LevelForAModuleIsTooLarge),
        }
    }

    /// The level parameter number `k`, which `its` declares, joined with its bound.
    fn with_its_bound(&mut self, its: TokIx, k: usize) -> SResult<antt_terms::level::Level> {
        use antt_terms::level::{Level, LevelParam};
        let own = Level::param(LevelParam(k as u32), 0);
        let bound = (self.cst.bounds).binary_search_by_key(&its, |it| it.0);
        Ok(match (bound, self.bounds_read.get(&its)) {
            (Ok(_), Some(least)) => own.max(least),
            (Ok(at), None) => {
                let least = self.level_over(&self.cst.bounds[at].1, k)?;
                own.max(self.bounds_read.entry(its).or_insert(least))
            }
            (Err(_), _) => own,
        })
    }

    /// What [`Self::import_line`] is to read for one leaf of a `use` line, written or given as data. The longest beginning of the leaf's
    /// path that the loader made available is the module (but see below, of an item beside a child); what is left is the item, and where nothing is left the leaf brings the
    /// module itself. `module_at`: where the beginning of so many segments stands.
    pub(super) fn words_of_a_leaf<'l>(
        &self,
        leaf: &Leaf<'l>,
        module_at: impl Fn(usize) -> Span,
    ) -> SResult<ImportWords<'l>> {
        let (whole, at) = (leaf.whole, leaf.at);
        let mut cut = leaf.within;
        // (a leaf that brings an item goes past a child of its spelling, if the module above has such an item)
        if let (Some(LeafForm::Item), false) = (leaf.form, leaf.syntax)
            && let Some((above, last)) = whole.rsplit_once('.')
            && self
                .available
                .contains_key(Unmarked::of(whole).characters())
            && let Some(Ok(table)) = self.available.get(Unmarked::of(above).characters())
            && (self.asked.has_a_row(table, last) || self.asked.hides(table, last))
        {
            cut = above.len();
        }
        let module = loop {
            if self.leads_to_a_module(&whole[..cut], leaf) {
                break &whole[..cut];
            }
            match whole[..cut].rfind('.') {
                Some(dot) => cut = dot,
                None => {
                    let first = whole.split('.').next().expect("a path has a segment");
                    return self.err(
                        at,
                        format!("module `{}` not found", crate::names::written(first)),
                    );
                }
            }
        };
        if module == crate::session::PRIM_MODULE_NAME
            && whole.starts_with(crate::session::NATIVE_MODULE_PREFIX)
        {
            return self.err(
                at,
                format!(
                    "`{}`: {NO_EXTENSION_SHIPS_IT}",
                    crate::names::written(whole)
                ),
            );
        }
        let module = ImportWord::given(module, module_at(module.split('.').count()));
        let (qualifier, using) = match whole[cut..].strip_prefix('.') {
            // the module itself, under its last segment or the alias
            None => {
                if leaf.syntax {
                    return self.err(
                        at,
                        format!("`{}` is a module, not syntax", crate::names::written(whole)),
                    );
                }
                if let Some(y) = &leaf.alias {
                    self.check_usable_word(y.text, y.at)?;
                    if atoms::has_a_hole(y.text) {
                        let why = "`◌` cannot stand in a module's name: it marks an operator's argument place";
                        return self.err(y.at, why);
                    }
                }
                let last = whole.rsplit('.').next().expect("a path has a segment");
                let qualifier = leaf.alias.unwrap_or(ImportWord::given(last, at));
                (Some(qualifier), Vec::new())
            }
            Some(rest) => {
                let item = ImportItem {
                    syntax: leaf.syntax,
                    name: ImportWord { text: rest, at },
                    rename: leaf.alias,
                };
                (None, vec![item])
            }
        };
        Ok(ImportWords {
            module: ModuleWord::of(module),
            settled: leaf.settled,
            qualifier: qualifier.map(ModuleWord::of),
            using,
            public: leaf.public,
            unfoldable: leaf.unfoldable,
            form: leaf.form,
            written: leaf.written,
            applied: leaf.applied.clone(),
        })
    }

    /// `use tree`: each leaf's path begins with a module that the loader made available, the longest such
    /// beginning, and goes on with a row of that module's table (or ends there: the module itself). The leaf makes
    /// one row of this module's table, under the path's last segment or the alias. A glob is kept for the header's end ([`Self::read_the_globs`]).
    pub(super) fn use_decl(&mut self, u: &'a cst::UseDecl, marks: &Marks) -> SResult<()> {
        let (public, unfoldable) = (marks.public.is_some(), marks.unfoldable.is_some());
        let leaves = u.leaves(public, unfoldable);
        // (such a line gives the file its parameters, whether or not its names are used)
        let two_dots = u.applied.as_ref().is_some_and(|it| it.rest.is_some());
        self.keep_the_empty_groups(u);
        // (a line that brings no name still has its arguments checked)
        if leaves.is_empty() && u.applied.is_some() && !two_dots {
            self.waiting_lines.push((u, (public, unfoldable)));
        }
        // (what this line has been refused for already: a module, and its missing child if that was the cause)
        let mut told_of = Vec::new();
        for (k, leaf) in leaves.iter().enumerate() {
            let applied = self.applied_on_the_way(u, leaf)?;
            let (waits, applied) = (applied.is_none(), applied.unwrap_or_default());
            if waits && k == 0 {
                self.waiting_lines.push((u, (public, unfoldable)));
            }
            let (mut whole, more, settled) = self.path_from_a_library_on(leaf);
            let mounted = self.by_its_mount(leaf);
            let fewer = mounted.as_ref().map_or(0, |(_, names)| names - 1);
            // (a hidden name leads nowhere, though another line has its module at hand)
            let first = antt_text::show::first_name(&whole);
            if more.is_none() && mounted.is_none() && self.mounts.hide(first) {
                let at = leaf.place_of(self.src, self.toks, 1);
                return self.err(at, self.leads_nowhere(first));
            }
            if more.is_none()
                && let written = leaf.whole(self.src, self.toks)
                && let Some(first) = written.split('.').next()
                && first != crate::session::PRIM_MODULE_NAME
            {
                let first = Unmarked::of(first).kept();
                match leaf.rooted(self.src, self.toks) {
                    true => self.behind_package.push(first),
                    false => self.read_as_libraries.push(first),
                }
            }
            let (read_in_scope, more) = (more.is_some(), more.unwrap_or(0));
            let through = read_in_scope.then(|| {
                let begins = self.text(*leaf.groups.first().unwrap_or(&leaf.path));
                Unmarked::of(begins.split('.').next().unwrap_or(begins)).kept()
            });
            let at = self.span(leaf.path);
            // (of a glob, `a.b.*`, the path is what stands before the `.*`)
            let glob = leaf.glob(self.src, self.toks);
            if glob {
                whole.truncate(whole.len() - ".*".len());
            }
            if let (true, Some(alias)) = (glob, leaf.alias) {
                return self.err(self.span(alias), format!("the glob of `{whole}` brings each name under its own spelling, so it takes no `as`: remove `as {}`, or name the one thing that is to be renamed, `from {} use … as …`", self.toks.written(self.src, alias), self.on_a_line(&whole), whole = crate::names::shown(&whole)));
            }
            if leaf.syntax && (public || unfoldable) {
                return self.err(at, "syntax is not passed on: a module's table holds names, and only a plug-in's module has syntax to give. Bring it in by a `use` line of its own, without `pub` or `unfoldable`");
            }
            // (A path of one name that stands for a longer one brings what it names under the name as it is written: `use Q` beside `use c.M as Q`.)
            let one_name = leaf.groups.is_empty() && !self.text(leaf.path).contains('.');
            let named_by = (leaf.alias).or((read_in_scope && one_name).then_some(leaf.path));
            let alias = named_by.map(|a| ImportWord {
                text: self.text(a),
                at: self.span(a),
            });
            // (a library that is named by its mount is brought under the last name of that path)
            let last = self.text(leaf.path).rsplit('.').next().unwrap_or_default();
            let by_its_mount = leaf.groups.is_empty() && !glob && !whole.contains('.');
            let alias = alias.or(by_its_mount.then(|| ImportWord::given(last, at)));
            if glob && (waits || !applied.is_empty()) {
                return self.finds(at, crate::matter::scope::Finding::LevelsReachNoModule);
            }
            let mut line = self.words_of_a_leaf(
                &Leaf {
                    whole: &whole,
                    within: match leaf.syntax {
                        true => whole.len() - self.text(leaf.path).len() - 1,
                        false => whole.len(),
                    },
                    settled,
                    syntax: leaf.syntax,
                    alias,
                    at,
                    public,
                    unfoldable,
                    form: match leaf.groups.is_empty() || glob {
                        true => Some(LeafForm::Module),
                        false => Some(LeafForm::Item),
                    },
                    written: Some(match leaf.rooted(self.src, self.toks) {
                        true => "package.",
                        false => "",
                    }),
                    applied,
                },
                |names| {
                    let written = names.saturating_sub(more).max(1) + fewer;
                    leaf.place_of(self.src, self.toks, written)
                },
            )?;
            let module = line.module.clone();
            let rest = line.using.first().map(|it| it.name.text);
            // (what is named covers what a glob brings, whichever stands first: so the globs are read when the header has ended)
            if glob {
                self.globs.push(glob::Glob {
                    mounts: self.mounts.clone(),
                    module: module.name.to_string(),
                    module_at: module.at,
                    rest: rest.map(str::to_string),
                    at,
                    public,
                    unfoldable,
                });
                continue;
            }
            self.leaves.push(HeaderLeaf {
                at: match u.applied.as_ref().filter(|_| leaf.groups.is_empty()) {
                    Some(it) => self.span(it.open).join(self.span(u.span_tokens().1)),
                    None => alias.map_or(at, |alias| at.join(alias.at)),
                },
                name: match (&line.qualifier, line.using.first()) {
                    (Some(qualifier), _) => qualifier.name.to_string(),
                    (None, Some(item)) => item.local().text.to_string(),
                    (None, None) => String::new(),
                },
                module: String::new(),
                items: Vec::new(),
                brought: None,
                counts: public || leaf.syntax || waits || two_dots,
                unfolds: false,
                through,
            });
            // (load the module now; bind the names later)
            if waits {
                (line.qualifier, line.using, line.form) = (None, Vec::new(), None);
                self.import_line(&line)?;
                continue;
            }
            if let Err(mut refusal) = self.import_line(&line) {
                let of = module.name.kept();
                let lacking = rest.filter(|name| {
                    !name.contains('.')
                        && !leaf.syntax
                        && self.not_to_be_had(of.characters(), name).is_some()
                });
                let in_braces = !leaf.groups.is_empty();
                // (a missing module: `M.Gone` or `M.Gone.Sub` with no braces, or `M.Gone.{x}`. What the leaf was to bring is the path's last name.)
                let gone = (rest.filter(|rest| !leaf.syntax && (!in_braces || rest.contains('.'))))
                    .map(antt_text::show::first_name)
                    .filter(|child| self.has_no_such_module(of.characters(), child));
                let gone_past = (gone.map(|child| (child, last)))
                    .or(lacking.filter(|_| in_braces).map(|name| (name, name)))
                    .map(|(name, local)| (name, alias.map_or(local, |alias| alias.text)))
                    .filter(|(name, local)| {
                        !(public || unfoldable || in_braces && self.text(leaf.path).contains('.'))
                            && self.may_be_gone_past(of.characters(), name, local, gone.is_some())
                    });
                // (such a leaf has a refusal of its own, so that a tool can take it out)
                let built_in = gone_past.is_some_and(|(name, local)| {
                    self.is_built_in_alone(of.characters(), name, local)
                });
                // (the refusal goes on with the line's later plain names that the module does not offer)
                if lacking.is_some() && !built_in {
                    let named = |l: &&cst::UseLeaf| !l.syntax && !l.glob(self.src, self.toks);
                    let by_itself = |l: &&cst::UseLeaf| {
                        let name = self.text(l.path);
                        (gone_past.is_some() && l.alias.is_none())
                            && self.is_built_in_alone(of.characters(), name, name)
                    };
                    let later: Vec<String> = (leaves[k + 1..].iter().filter(named))
                        .filter(|l| !by_itself(l))
                        .map(|l| self.path_from_a_library_on(l).0)
                        .collect();
                    let others = self.others_not_to_be_had(of.characters(), &later);
                    if !others.is_empty() {
                        refusal.message.append(others);
                    }
                }
                let begins = self.text(*leaf.groups.first().unwrap_or(&leaf.path));
                if let Some(covered) = self.of_a_covered_library(at, begins) {
                    refusal.message.append(covered);
                }
                if let Some((_, local)) = gone_past {
                    self.leaves.pop();
                    // (what is built in means in the file what it will mean once the leaf is gone)
                    if built_in {
                        self.errors.push(refusal);
                        continue;
                    }
                    let of = (of, gone.map(str::to_string));
                    if !told_of.contains(&of) {
                        told_of.push(of);
                        self.errors.push(refusal.clone());
                    }
                    let named_by = leaf.alias.unwrap_or(leaf.path);
                    (self.refused_leaves).push((named_by, local.to_string(), refusal));
                    continue;
                }
                return Err(refusal);
            }
        }
        Ok(())
    }

    /// Whether the file can be read on without the item `name`, which `module` does not offer and a leaf asks for as `local`. Not without an operator that is not built in, whose fixity
    /// the parser wants (`_+_` is a common way to write one); not if `name` is a child module, or `*`, by which a glob may be meant; and not if the module shows nothing at all, as one that comes as a part does,
    /// unless `gone`: `name` is a missing module.
    fn may_be_gone_past(&self, module: &str, name: &str, local: &str, gone: bool) -> bool {
        let Some(Ok(exports)) = self.available.get(module) else {
            return false;
        };
        let operator = atoms::has_a_hole(local) || local.starts_with('_') || local.ends_with('_');
        (!operator || self.is_built_in_alone(module, name, local))
            && name != "*"
            && self.a_child_to_be_named(module, name).is_none()
            && (gone
                || self.asked.hides(exports, name)
                || self.asked.has_names(exports, self.header_told))
    }

    /// Whether `module` has no name and no child called `name`, private or not. False where parts give its children.
    fn has_no_such_module(&self, module: &str, name: &str) -> bool {
        let lines = self.mod_lines_for_the_leaves.as_ref();
        lines.is_some_and(|it| it.lacks_the_child(module, Unmarked::of(name).characters()))
            && self.not_to_be_had(module, name) == Some(false)
    }

    /// What `name` spells, if that needs no `use` line: a name of the prelude that is open here, or a symbol of the syntax, as `×` for `◌×◌`.
    fn built_in<'n>(&self, name: &'n str) -> Option<&'n str> {
        if (self.header().imports.members(name)).any(|m| m.came == Came::Unasked) {
            return Some(name);
        }
        let symbol = name.trim_matches([atoms::HOLE, '_']);
        let word = crate::token::Rw::lookup(symbol).filter(|_| symbol != name);
        word.filter(|word| !word.is_wordlike()).map(|_| symbol)
    }

    /// Whether a leaf asks `module`, which has no such name at all, for what is built in, under its own name.
    fn is_built_in_alone(&self, module: &str, name: &str, local: &str) -> bool {
        local == name
            && self.built_in(name).is_some()
            && self.not_to_be_had(module, name) == Some(false)
    }

    /// The header has ended: the name of each of [`Self::refused_leaves`] is brought in as a definition that was not admitted, so that its users are skipped. The row is
    /// marked `pattern`, since the name may have been meant for a constructor. A name that another leaf brings, or that the file declares, keeps that meaning.
    pub(super) fn enter_refused_leaves(&mut self, decls: &[DeclId], admit: &mut dyn Admit) {
        if self.refused_leaves.is_empty() {
            return;
        }
        let declared = self.declared_anywhere(decls);
        for (tok, name, e) in std::mem::take(&mut self.refused_leaves) {
            if declared.contains(&name.as_str())
                || self.header().qualifiers.has(&Unmarked::of(&name))
                    && (self.module_rows()).any(|row| row.spelling == Unmarked::of(&name))
                || self.header().imports.is_asked_for(&name, false)
            {
                continue;
            }
            let table = self.globals.for_the_session();
            table.mark_pattern(GlobalId(table.len() as u32));
            let row = [(tok, GlobalKind::Def, None)];
            let entered = admit.unscoped(
                self.toks_view(),
                self.globals.for_the_session(),
                self.file,
                None,
                &row,
                &e,
            );
            for (_, g) in entered {
                self.may_unfold.insert(g);
                self.names_of_refused_leaves.push(g);
                let row = Import::lent_as(name.clone(), g, None);
                let header = &mut self.frames.lines_mut(HEADER).imports;
                header.enter(row, Came::Asked, &|_| None, &mut self.ops);
            }
        }
    }

    /// `e`, or a note in its place if it stands at the name of a refused leaf, or at a path that begins with one: what the name is cannot be told yet.
    pub(super) fn or_for_a_refused_leaf(&self, e: ScopeError) -> ScopeError {
        if self.names_of_refused_leaves.is_empty() {
            return e;
        }
        let first = e.span.text(self.src).split('.').next().unwrap_or_default();
        match self.lookup_frames(first.trim_matches(['«', '»'])) {
            Some(Visible::Global(g)) if self.names_of_refused_leaves.contains(&g) => ScopeError {
                message: format!(
                    "not checked: a `use` line that is refused asks for `{first}`. Once that line is accepted, this is checked"
                )
                .into(),
                kind: ScopeErrorKind::NotChecked,
                ..e
            },
            _ => e,
        }
    }

    /// For the refusal of the path `path` at `at`, in a `use` line or in a term, whose first name the loader read in this module's own scope. If that name is also a library's that the
    /// file may name: what it stands for here, and how the library is written. The author may have meant the library.
    pub(super) fn of_a_covered_library(&self, at: Span, path: &str) -> Option<String> {
        let nearer = self.heads.get(&at).filter(|n| n.covers_a_library)?;
        Some(format!(
            ". Here `{first}` stands for `{}`, which is nearer than the library `{first}`: the library is written `package.{first}`",
            crate::names::shown(&self.mounts.written(&nearer.path)),
            first = crate::names::shown(path.split('.').next().unwrap_or(path))
        ))
    }

    /// If `leaf`'s path begins with a mount: the path from the library's name on, and how many of its names the mount's path has.
    fn by_its_mount(&self, leaf: &cst::UseLeaf) -> Option<(String, usize)> {
        let written = leaf.whole(self.src, self.toks);
        let module = match leaf.groups.is_empty() {
            true => &written,
            false => written.rsplit_once('.').map_or("", |(before, _)| before),
        };
        let at_the_top = !self.heads.contains_key(&self.span(leaf.path));
        let (whole, names) = at_the_top.then(|| self.by_the_mounts(module))??;
        Some((format!("{whole}{}", &written[module.len()..]), names))
    }

    /// The whole path of `leaf`, a leaf of a `use` line of this text, from a library's name on. Where the loader read the path's first name in this module's own scope, what the name
    /// stands for there is put in its place ([`Self::with_heads`]), and the number says how many names that adds. The loader knows the modules on the way by such paths. Last: [`ImportWords::settled`].
    pub(super) fn path_from_a_library_on(
        &self,
        leaf: &cst::UseLeaf,
    ) -> (String, Option<usize>, usize) {
        let written = leaf.whole(self.src, self.toks);
        let Some(nearer) = self.heads.get(&self.span(leaf.path)) else {
            let mounted = self.by_its_mount(leaf);
            return (mounted.map_or(written, |(whole, _)| whole), None, 0);
        };
        let rest = written.split_once('.').map(|(_, rest)| rest);
        // (an item and a module under one name)
        let (through, a_module) = match (&nearer.item, rest) {
            (Some(item), Some(rest)) if self.is_read_behind_the_item(item, &nearer.path, rest) => {
                (item, false)
            }
            _ => (&nearer.path, nearer.a_module),
        };
        let more = through.split('.').count() - 1;
        let settled = if a_module { more + 1 } else { 0 };
        let whole = rest.map_or(through.clone(), |rest| format!("{through}.{rest}"));
        let module = match leaf.groups.is_empty() {
            true => &whole,
            false => whole.rsplit_once('.').map_or("", |(before, _)| before),
        };
        match self.below_a_mount(module) {
            Some((below, _)) => (format!("{below}{}", &whole[module.len()..]), Some(0), 0),
            None => (whole, Some(more), settled),
        }
    }

    /// Whether `rest`, behind a first name that means both the item at the path `item` and the module `module`, is read among the item's members: it is one name, the item has a
    /// member of that name, and the module does not have that very thing under the name. So [`Self::a_use_path_goes_into`] has it for a table that has both under one spelling.
    fn is_read_behind_the_item(&self, item: &str, module: &str, rest: &str) -> bool {
        // the module in whose table the item's path ends, through rows that denote modules, and the item's name there
        let mut cut = item.len();
        let table = loop {
            match self.available.get(Unmarked::of(&item[..cut]).characters()) {
                Some(Ok(table)) => break table,
                Some(Err(_)) => return false,
                None => match item[..cut].rfind('.') {
                    Some(dot) => cut = dot,
                    None => return false,
                },
            }
        };
        let (mut table, Some(mut name)) = (Arc::clone(table), item[cut..].strip_prefix('.')) else {
            return false;
        };
        while let Some((head, further)) = name.split_once('.') {
            let Some(row) = self.asked.module_named(&table, &Unmarked::of(head)) else {
                return false;
            };
            (table, name) = (self.as_this_file_sees(&row.table), further);
        }
        if !self.is_a_member_behind_a_row(&table, name, rest) {
            return false;
        }
        let named = self.asked.named(&table, name);
        let module = self.available.get(Unmarked::of(module).characters());
        let ([item], Some(Ok(module))) = (&named[..], module) else {
            return true;
        };
        let there = self.asked.named(module, rest);
        there.is_empty() || there.iter().any(|r| self.covers(item.global, r))
    }

    /// If the module `module` offers this file nothing under the plain name `name`: whether it has that name and keeps it private.
    fn not_to_be_had(&self, module: &str, name: &str) -> Option<bool> {
        let Some(Ok(exports)) = self.available.get(module) else {
            return None;
        };
        let there = self.asked.has_a_row(exports, name)
            || (self.asked.module_named(exports, &Unmarked::of(name))).is_some()
            || self.asked.has_syntax(exports, name, self.header_told);
        (!there).then(|| self.asked.hides(exports, name))
    }

    /// For the end of the refusal of a name that `module` does not offer: those of `later`, the whole paths of the leaves further on in the
    /// `use` line, that are plain names of that module and are not offered either.
    #[cold]
    #[inline(never)]
    fn others_not_to_be_had(&self, module: &str, later: &[String]) -> String {
        let (mut private, mut absent, mut built_in) = (Vec::new(), Vec::new(), Vec::new());
        let names = (later.iter())
            // (a path that is itself a module, a child of this one, asks nothing of this one's table)
            .filter(|whole| self.available.get(whole.as_str()).is_none())
            .filter_map(|whole| whole.strip_prefix(module)?.strip_prefix('.'))
            .filter(|name| !name.contains('.'));
        for name in names {
            let mut shown = format!("`{}`", crate::names::shown(&name));
            let list = match self.not_to_be_had(module, name) {
                Some(true) => &mut private,
                Some(false) if self.a_child_to_be_named(module, name).is_some() => continue,
                Some(false) if self.built_in(name).is_some() => &mut built_in,
                Some(false) => {
                    if let Some(Ok(table)) = self.available.get(module)
                        && let Some(crate::matter::scope::Hint::DidYouMean { name }) =
                            self.the_nearest_in(table, name)
                    {
                        shown += &format!(" (did you mean `{}`?)", name.spelled());
                    }
                    &mut absent
                }
                None => continue,
            };
            if !list.contains(&shown) {
                list.push(shown);
            }
        }
        let told = |what: &str, names: Vec<String>| {
            (!names.is_empty()).then(|| format!("{what}: {}", names.join(", ")))
        };
        let parts = [
            told("private", private),
            told("not found", absent),
            told("built in", built_in),
        ];
        let parts: Vec<String> = parts.into_iter().flatten().collect();
        match parts.is_empty() {
            true => String::new(),
            false => format!(". Further on in this line, {}", parts.join("; ")),
        }
    }

    /// One module's part of a `use` line, written or given as data.
    ///
    /// The module must be one that the loader made available. Its `qualifier`, if the line gives it one, must be new here
    /// ([`Self::qualifier_is_new`]). Each item must be a row of the module's table as this file
    /// sees it (all constructors of that spelling come together), and enters under its own name or its alias.
    pub(super) fn import_line(&mut self, i: &ImportWords<'_>) -> SResult<()> {
        // (no check of an operator's name here: a module's name is one atom for each segment)
        let mname = i.module.name.to_string();
        let refused = |why: WhyNot| crate::message::ImportRefused {
            mounts: self.mounts.clone(),
            written: mname.clone(),
            from: self.module_name.clone(),
            why,
        };
        if i.using.iter().any(|it| it.syntax) && self.plugins.of_module(&mname).is_none() {
            return self.err(
                i.module.at,
                refused(crate::plugin::not_registered(&mname).why),
            );
        }
        let exports = match self.available.get(&mname) {
            Some(Ok(e)) => Arc::clone(e),
            Some(Err(
                WhyNot::NoSuchBeginning { .. }
                | WhyNot::InWords { .. }
                | WhyNot::NeitherChildNorName { .. },
            )) if i.written == Some("")
                && let Some(line) = self.line_of_the_block(antt_text::show::first_name(&mname)) =>
            {
                let finding = crate::matter::scope::Finding::LineBeginsAtABlockBelow { line };
                return self.finds(i.module.at, finding);
            }
            Some(Err(why)) => {
                let by_a_glob = match why {
                    WhyNot::NoSuchBeginning { first, .. } => {
