// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `use` lines that are read where declarations are: those among the declarations, and those of the header that give terms to a module or go through a name that such a line brings.

use super::*;
use crate::matter::scope::Finding;
use antt_text::show::Step;
use layers::{Module, Takes};

/// A name that such a line has brought, or such a name of the header's, if it passes terms or leads to names that do.
pub(super) struct UsedHere {
    name: String,
    /// [`OpenedFrom::Used`] or [`OpenedFrom::UsedBehind`]
    means: OpenedFrom,
    fixity: Option<Fixity>,
    /// its line was read here, and not with the header
    late: bool,
    /// it is told with the others of its kind ([`Scoper::plain_names_in_force`])
    plain: bool,
}

/// What is told with each group, until a block or a line begins or ends, or a name is bound that a line brings.
#[derive(Default)]
pub(super) struct InForce {
    /// [`Scoper::used_in_force`]
    used: std::cell::OnceCell<Vec<OpenedHere>>,
    /// [`Scoper::covered_for_good`]
    covered: std::cell::OnceCell<Vec<String>>,
}

/// Whether it is a block's table behind a name that has arguments, so that a line gives it the rest of its terms.
fn takes_the_rest(table: &ModuleExports) -> bool {
    let given = &table.taken_at;
    table.block_in > 0 && !given.is_empty() && !given.is_same() && given.all_given()
}

impl<'a, 't> Scoper<'a, 't> {
    /// The definition [`PARAMETERS`] of the block that is named at `at`, under the name that is made of `hint`.
    pub(super) fn make_the_parameters(
        &mut self,
        admit: &mut dyn Admit,
        (hint, public): (&str, bool),
        at: Span,
    ) -> SResult<(Option<Scoped>, Import)> {
        let mut g = self.new_group(None, true);
        let from = g.nodes();
        let nothing = g.record_lit(Vec::new(), at);
        g.made_for_no_text(from);
        let name = self.generated_for_an_open(hint, at);
        let name = crate::names::NameRef::of_name_tok(name);
        self.admit_made(admit, g.arguments(nothing, name), public)
    }

    fn admit_made(
        &mut self,
        admit: &mut dyn Admit,
        built: Result<crate::session::entry::Built<'t>, b::Misuse>,
        public: bool,
    ) -> SResult<(Option<Scoped>, Import)> {
        let built = built.unwrap_or_else(|m| crate::build::scope_checker_misused_the_builder(&m));
        let mut g = built.into_scoped();
        g.private = !public;
        let (tok, names) = (g.declared_names()[0], shown::bodies_of(&g, true));
        let name = self.text(tok).to_string();
        let (back, made) = self.admit_unnamed(admit, g)?;
        self.note_definitions(&[(tok, made)], &Sealing::default(), false, names);
        // (both answers are dropped: the session reports the refusal)
        _ = (admit.fields_of_the_open(), admit.refused_the_open());
        Ok((back, Import::lent_as(name, made, None)))
    }

    /// The header's lines that waited for the file's parameters.
    // TODO: they should cover what a glob brings, as other lines do
    pub(super) fn read_the_lines_that_waited(
        &mut self,
        admit: &mut dyn Admit,
    ) -> SResult<Vec<Scoped>> {
        let mut waiting = std::mem::take(&mut self.waiting_lines);
        let names = (waiting.iter().flat_map(|it| it.0.leaves(false, false)))
            .map(|it| (it.local(), Takes::Applied(false, false)));
        (self.frames).cover(self.frames.top(), self.by_name(names));
        let mut out = Vec::new();
        while !waiting.is_empty() {
            // (a line whose path begins with a name of a later one comes after that)
            let free = |it: &(&cst::UseDecl, _)| {
                let path = self.text(it.0.tree.span_tokens().0);
                (self.covered_below(antt_text::show::first_name(path))).is_none_or(|by| {
                    let (first, last) = it.0.span_tokens();
                    (first..=last).contains(&by.0)
                })
            };
            let (line, marks) = waiting.remove(waiting.iter().position(free).unwrap_or(0));
            out.extend(self.late_line(line, marks, admit)?);
        }
        self.share_constructors_with_the_header();
        self.read_the_empty_groups();
        Ok(out)
    }

    /// Keeps `u`'s empty groups for [`Self::read_the_empty_groups`], but for a path that is given arguments, which is read with them.
    pub(super) fn keep_the_empty_groups(&mut self, u: &cst::UseDecl) {
        let given = u.applied.as_ref().is_some_and(|it| it.rest.is_none());
        let groups = u.empty_groups().into_iter();
        (self.empty_groups).extend(groups.filter(|it| !given || !it.groups.is_empty()));
    }

    /// Refuses each empty group whose path leads to no module. The path is read like a path in a term. A path that begins with a name from a waiting line is kept for later.
    pub(super) fn read_the_empty_groups(&mut self) {
        if self.empty_groups.is_empty() {
            return;
        }
        let waiting = (self.waiting_lines.iter()).flat_map(|it| it.0.leaves(false, false));
        let later =
            TextSet::from_iter(waiting.filter_map(|it| self.text(it.local()).rsplit('.').next()));
        for group in std::mem::take(&mut self.empty_groups) {
            let (path, at) = (group.whole(self.src, self.toks), self.span(group.path));
            let rooted = group.rooted(self.src, self.toks);
            if !rooted && later.contains(antt_text::show::first_name(&path)) {
                self.empty_groups.push(group);
            } else if let Err(e) = self.module_at_the_end_of(&path, rooted, at) {
                let e = self.or_for_a_refused_leaf(e);
                if e.kind != ScopeErrorKind::NotChecked {
                    self.empty_groups_refused.push(e);
                }
            }
        }
    }

    /// The table of the module to which `path`, at `at`, leads.
    pub(super) fn module_at_the_end_of(
        &self,
        path: &str,
        rooted: bool,
        at: Span,
    ) -> SResult<Arc<ModuleExports>> {
        // (`_` is no item's name, so the walk ends at the module)
        let names = &format!("{path}._");
        if let Some((table, "_")) = self.module_path_read(Dotted { rooted, names }, at)
            && let Some(table) = self.for_a_line(table)
        {
            return Ok(table);
        }
        let first = antt_text::show::first_name(path);
        let past = |e| self.or_past_what_hides(e, (first, rooted));
        let block = self.block_named(first).filter(|_| !rooted);
        if let Some((k, _)) = block.filter(|it| self.is_below(it.0).is_some()) {
            let line = self.line_below(k, at)?;
            return (self.finds(at, Finding::LineBeginsAtABlockBelow { line })).map_err(past);
        }
        let begins = || self.path_begins(Dotted { rooted, names });
        let bars = match self.asked.for_what_only_a_refusal_tells(begins) {
            it if matches!(it, Begins::Own(_)) || self.named.by_the_own_path.get() => {
                return self.finds(at, Finding::UseOfTheFilesOwnPath);
            }
            means::Begins::NotHad(module, rest) => {
                let whole = format!("{module}.{rest}");
                self.not_had_on_the_way(whole.trim_end_matches("._"), "_", true)
            }
            _ => self.not_had_on_the_way(path, "_", rooted),
        };
        let names = path;
        match bars {
            Some(bars) => self.err(at, Self::barred(Dotted { rooted, names }, bars)),
            None => {
                let path = Self::dotted_name(Dotted { rooted, names });
                (self.finds(at, Finding::PathOfAUseLeadsToNoModule { path })).map_err(past)
            }
        }
    }

    /// `e`, with the way to the child or library `first`, if a name of a named block hides it.
    fn or_past_what_hides(&self, mut e: ScopeError, (first, rooted): (&str, bool)) -> ScopeError {
        let library = || self.leads_on(first).then(|| first.to_string());
        let hidden = (!rooted && self.frames.a_table_has(first))
            .then(|| self.own_child_named(first).or_else(library));
        if let Some(it) = hidden.flatten() {
            let it = crate::names::written_behind_package(&self.mounts.written(&it));
            let first = crate::names::shown(first);
            (e.message).advise(format!("what `{first}` hides is written `{it}`"));
        }
        e
    }

    /// Reads `u`. `marks`: `pub` and `unfoldable`. A refused line of the header that is `pub` or brings a module stops the file, but not a reading of the names alone; of another, the names are entered as not admitted.
    pub(super) fn late_line(
        &mut self,
        u: &'a cst::UseDecl,
        marks: (bool, bool),
        admit: &mut dyn Admit,
    ) -> SResult<Vec<Scoped>> {
        self.known = None;
        let leaves = u.leaves(marks.0, marks.1);
        let (in_the_body, top) = (u.in_the_body, self.frames.top());
        self.lines_of = match self.frames[top].module {
            _ if !in_the_body => HEADER,
            Some(ModuleId::OF_THE_LINE) => FILE,
            _ => top,
        };
        self.uncover(leaves.iter().map(cst::UseLeaf::local));
        let lines = self.lines_in_hand();
        let had = (
            lines.used.len(),
            lines.used_modules.len(),
            self.leaves.len(),
        );
        let rows = lines.used.iter().take_while(|_| marks.0 && in_the_body);
        let public = Vec::from_iter(rows.map(|it| it.public));
        let mut back = Vec::new();
        let read = (self.late_leaves((u, marks), &leaves, (&mut back, admit)))
            .and_then(|()| self.pass_nothing_private(&leaves))
            .and_then(|()| self.in_one_step(&leaves, (&mut back, admit)));
        #[expect(
            clippy::disallowed_methods,
            reason = "the ids are of rows that the line asked a table for"
        )]
        let said = self.globals.looks().as_its_table_says();
        let lines = self.lines_in_hand();
        let brought = (lines.used[had.0..].iter()).map(|row| UsedHere {
            plain: in_the_body
                && u.applied.is_none()
                && row.passes.is_empty()
                && !atoms::has_a_hole(&row.spelling)
                && said.data_type_of(row.global).is_none()
                && !said.is_an_instance(row.global),
            name: row.spelling.clone(),
            means: OpenedFrom::Used(row.global, row.passes.clone()),
            fixity: row.fixity,
            late: true,
        });
        let mut here = Vec::from_iter(brought);
        // (a type that has come beside a module's name covers some of what was told)
        let told = |name: &&str| {
            let behind = |it: &UsedHere| matches!(it.means, OpenedFrom::UsedBehind(_));
            lines.shared.contains_key(*name)
                && (lines.told.iter()).any(|it| it.name == *name && behind(it))
        };
        let shared = here.iter().map(|it| &*it.name).filter(told);
        let modules = lines.used_modules[had.1..].iter();
        let modules = (modules.map(|it| it.spelling.characters()).chain(shared))
            .filter_map(|it| self.told_behind(it));
        let mut modules = Vec::from_iter(modules);
        self.leaves.truncate(had.2);
        let lines = self.frames.lines_mut(self.lines_of);
        let anew = |it: &UsedHere| modules.iter().any(|new| new.name == it.name);
        if !modules.is_empty() {
            (lines.told).retain(|it| matches!(it.means, OpenedFrom::Used(..)) || !anew(it));
        }
        lines.told.append(&mut here);
        lines.told.append(&mut modules);
        if in_the_body {
            let rows = (lines.used.iter_mut()).take_while(|_| marks.0 && read.is_err());
            let was = public.into_iter().chain(std::iter::repeat(false));
            rows.zip(was).for_each(|(row, was)| row.public = was);
            lines.used_modules.truncate(had.1);
        }
        self.lines_of = HEADER;
        self.in_force = Default::default();
        match read {
            // (other modules are found by the header's rows for modules)
            // (if that reading stopped, no module would be fetched for the paths in the file's terms)
            Err(e)
                if !in_the_body
                    && leaves.iter().any(|it| it.public || it.groups.is_empty())
                    && !self.goes_on_past(&e) =>
            {
                return Err(e);
            }
            Err(e) => self.refuse_leaves(admit, &leaves, e),
            Ok(()) => {}
        }
        if in_the_body {
            self.keep_the_empty_groups(u);
            self.read_the_empty_groups();
        }
        Ok(back)
    }

    /// What the rows pass that `leaves` have made or marked.
    fn passed_by_the_rows_of(&self, leaves: &[cst::UseLeaf]) -> impl Iterator<Item = &Passes> {
        let named = move |row: &str, module: bool| {
            (leaves.iter().filter(|it| it.groups.is_empty() == module))
                .any(|it| self.last_name(it.local()) == row)
        };
        let lines = self.lines_in_hand();
        let modules =
            (lines.used_modules.iter()).filter(move |row| named(row.spelling.characters(), true));
        (lines
            .used
            .iter()
            .filter(move |row| named(&row.spelling, false)))
        .map(|row| &row.passes)
        .chain(modules.map(|row| &row.table.taken_at))
    }

    /// Refuses the rows of a `pub` line, if they pass the arguments of a line of this file that name something private.
    fn pass_nothing_private(&self, leaves: &[cst::UseLeaf]) -> SResult<()> {
        let Some(leaf) = leaves.first().filter(|leaf| leaf.public) else {
            return Ok(());
        };
        (self.passed_by_the_rows_of(leaves))
            .flat_map(|passes| passes.rows().map(GlobalId))
            .try_for_each(|line| {
                self.arguments_show_nothing_private((self.span(leaf.local()), line), leaf.local())
            })
    }

    /// Where the rows of a `pub` line give terms to a line that gives terms, a definition is made that lists what that comes to. So terms do not double from one module that passes them on to the next.
    fn in_one_step(
        &mut self,
        leaves: &[cst::UseLeaf],
        (back, admit): (&mut Vec<Scoped>, &mut dyn Admit),
    ) -> SResult<()> {
        let Some(leaf) = (leaves.first()).filter(|it| it.public && !self.in_a_named_block()) else {
            return Ok(());
        };
        let (at, mut made) = (self.span(leaf.local()), Vec::<Passes>::new());
        for passes in Vec::from_iter(self.passed_by_the_rows_of(leaves).cloned()) {
            // (Only where they begin at a line of this file: the definition takes its parameters, and so must the steps that it stands for.)
            if let [Step::Terms(_), ..] = passes.steps()
                && passes.all_given()
                && let [.., Step::Terms(_), Step::Terms(last)] = passes.fewest()
                && !made.contains(&passes)
            {
                let before = passes.fewest().split_last().expect("two").1;
                let mut g = self.new_group(None, true);
                let from = g.nodes();
                let listed = g.global_at(GlobalId(*last), Passes::by(before.to_vec()), at);
                g.made_for_no_text(from);
                let hint = self.text(leaf.local()).rsplit('.').next();
                let name = self.name_for_a_value(hint.unwrap_or_default(), at);
                let (group, row) = self.admit_made(admit, g.arguments(listed, name), true)?;
                back.extend(group);
                made.push(passes.by_way_of(&[Step::Terms(row.global.0)]));
                self.made_rows.push(row);
            }
        }
        let one = |passes: &Passes| made.iter().find(|it| *it == passes).cloned();
        let lines = self.frames.lines_mut(self.lines_of);
        for row in &mut lines.used {
            row.passes = one(&row.passes).unwrap_or(row.passes.clone());
        }
        for row in &mut lines.used_modules {
            if let Some(one) = one(&row.table.taken_at) {
                Arc::make_mut(&mut row.table).taken_at = one;
            }
        }
        Ok(())
    }

    fn refuse_leaves(&mut self, admit: &mut dyn Admit, leaves: &[cst::UseLeaf], e: ScopeError) {
        let named = leaves.iter().filter(|it| !it.glob(self.src, self.toks));
        let list = named.map(|leaf| cst::UsingItem {
            under: [].into(),
            name: match self.text(leaf.local()).rsplit_once('.') {
                Some((_, last)) => self.given_for_an_open(last, self.span(leaf.local())),
                None => leaf.local(),
            },
            alias: None,
        });
        let list = Vec::from_iter(list);
        self.enter_failed_names(admit, &list, &e);
        if e.kind != ScopeErrorKind::NotChecked {
            self.errors.push(e);
        }
    }

    fn late_leaves(
        &mut self,
        (u, marks): (&'a cst::UseDecl, (bool, bool)),
        leaves: &[cst::UseLeaf],
        (back, admit): (&mut Vec<Scoped>, &mut dyn Admit),
    ) -> SResult<()> {
        let empty = u.empty_groups();
        let (first, Some(some)) = (u.tree.span_tokens().0, leaves.first().or(empty.first())) else {
            return Ok(());
        };
        let (path, at) = (self.text(first), self.span(first));
        let in_the_body = u.in_the_body;
        if in_the_body && u.applied.as_ref().is_some_and(|it| it.rest.is_some()) {
            return self.finds(at, Finding::TwoDotsBelowTheHeader);
        }
        let plain = in_the_body && u.applied.is_none();
        if let Some(it) = (leaves.iter()).find(|it| plain && it.glob(self.src, self.toks)) {
            return self.finds(self.span(it.path), Finding::GlobAmongDeclarations);
        }
        if in_the_body && (marks.0 || marks.1) {
            let named = self.frames[self.lines_of].block.is_some();
            if !(marks.0 && (named || self.lines_of == FILE && u.applied.is_none())) {
                return self.finds(self.span(u.kw), Finding::MarkOnAUseAmongDeclarations);
            }
            if u.applied.as_ref().is_some_and(|it| it.levels.is_none()) {
                return self.finds(self.span(u.kw), Finding::PubLineInABlockGivesArguments);
            }
            if leaves.iter().any(|it| it.groups.is_empty()) {
                return self.finds(at, Finding::ModulePassedOnAmongDeclarations);
            }
        }
        let (rooted, first) = (
            some.rooted(self.src, self.toks),
            antt_text::show::first_name(path),
        );
        // (`use T.{T}` further down leaves the module in sight, if `T` is a type)
        let held = (plain || self.in_a_named_block()) && !rooted;
        let taken = self.covered_before_a_dot(path).filter(|_| held);
        let itself =
            |it: &(_, Takes)| matches!(it.1, Takes::Line(_, true) | Takes::Applied(_, true));
        let below = self.frames.uncover(first, itself);
        let read = (|| {
            if taken.is_some() && self.covered_before_a_dot(path).is_some() {
                (self.refuse_hidden_as((first, path, at), false, taken))
                    .map_err(|e| self.or_past_what_hides(e, (first, rooted)))?;
            }
            let brought = (self.frames.qualifier(first)).is_some_and(|it| self.holds_the_block(it));
            let a_block = !rooted && (brought || self.block_named(first).is_some());
            if plain && self.lines_of == FILE && !a_block {
                if !rooted && self.a_block_that_has(first, false).is_some() {
                    return self.err(at, self.is_not_in_scope(first));
                }
                return self.err(
                    at,
                    "no block of this name is in scope here, so move this line to the header",
                );
            }
            if (leaves.iter()).any(|it| !plain && (it.syntax || it.glob(self.src, self.toks))) {
                return self.finds(at, Finding::LevelsReachNoModule);
            }
            // (all paths are read before a leaf hides their first name)
            Ok(match plain {
                true => {
                    Vec::from_iter(leaves.iter().map(|it| self.path_of_a_late_leaf(it, rooted)))
                }
                false => vec![Ok((self.module_at_the_end_of(path, rooted, at)?, None, at))],
            })
        })();
        (below.into_iter()).for_each(|(at, it)| self.frames.cover(at, it));
        let mut read = read?;
        if let (Some(_), Some(Ok((table, ..)))) = (taken, read.first()) {
            let rows = |it: &cst::UseLeaf| self.asked.named(table, self.last_name(it.path));
            if !matches!(self.asked.named(table, first)[..], [of] if self.asked.is_namespace(table, of)
                && !leaves.iter().flat_map(rows).any(|it| self.covers(of.global, it)))
            {
                self.refuse_hidden_as((first, path, at), false, taken)?;
            }
        }
        if plain {
            for (leaf, from) in leaves.iter().zip(read) {
                match from.and_then(|it| self.plain_late_leaf((u, leaf), it, rooted, admit)) {
                    Err(e) if !leaf.public => {
                        self.refuse_leaves(admit, std::slice::from_ref(leaf), e);
                    }
                    read => read?,
                }
            }
            return Ok(());
        }
        let mut table = read.remove(0)?.0;
        if some.groups.is_empty() && self.came_by_a_private_row.get() {
            if some.public {
                let module = self.module_had(&table);
                return self.finds(at, Finding::PrivateModuleIsNotPassedOn { module });
            }
            let name = Unmarked::of(self.last_name(some.local())).kept();
            self.from_private_rows.push(name);
        }
        if let Some(applied) = &u.applied {
            let passes = match &applied.levels {
                Some(levels) => {
                    let levels = levels.iter().map(|l| self.level_to_pass(l).map(Some));
                    Passes::new(levels.collect::<SResult<_>>()?)
                }
                None => {
                    let (group, made) = self.arguments(applied, (&table, some), admit)?;
                    back.extend(group);
                    Passes::by([Step::Terms(made.0)])
                }
            };
            if marks.0 && in_the_body && !passes.begins_below(0) {
                return self.finds(at, Finding::PubLineInABlockGivesArguments);
            }
            table = match applied.levels.is_none() && takes_the_rest(&table) {
                true => self.taken_at(table, passes),
                false => self.applied_to(table, passes, at)?,
            };
        }
        (self.frames.lines_mut(self.lines_of).read).push((u, Arc::clone(&table)));
        let item = |it| {
            let whole = cst::UseLeaf::whole(it, self.src, self.toks);
            (it, whole.get(path.len() + 1..).map(String::from))
        };
        let leaves = Vec::from_iter(leaves.iter().map(item));
        self.late_leaves_from((table, at), (&leaves, [in_the_body, false, rooted]), admit)
    }

    /// The table from which a leaf of a line among declarations takes, if the line applies nothing; with what is taken, and the place of the path to it, which is read as a term's is.
    fn path_of_a_late_leaf(
        &self,
        leaf: &cst::UseLeaf,
        rooted: bool,
    ) -> SResult<(Arc<ModuleExports>, Option<String>, Span)> {
        let whole = leaf.whole(self.src, self.toks);
        let path = match whole.rsplit_once('.') {
            Some((before, _)) if !leaf.groups.is_empty() => before,
            _ => &whole,
        };
        let at = leaf.place_of(self.src, self.toks, path.split('.').count());
        let mut from = (self.module_at_the_end_of(path, rooted, at), path);
        let an_item = whole.len() > path.len();
        // (the last name may be a type's, whose members come first; or its module is still to be fetched)
        if let (true, Some((before, last))) = (an_item, path.rsplit_once('.'))
            && (from.0.is_err() || self.named.came_by_a_row.get())
            && let was = (self.asked.after_a_refusal).replace(from.0.is_err())
            && let above = self.module_at_the_end_of(before, rooted, at)
            && let (Ok(above), ()) = (above, self.asked.after_a_refusal.set(was))
            && match from.0 {
                Ok(_) => self.is_a_member_behind_a_row(&above, last, &whole[path.len() + 1..]),
                Err(_) => self.asked.has_a_row(&above, last),
            }
        {
            from = (Ok(above), before);
        }
        // (or the first, if a line has brought it)
        if let (Err(_), true, false) = (&from.0, an_item, rooted)
            && let (Some(of), None) = (self.type_named(path), self.lookup_local(path))
            && let member = &whole[path.len() + 1..]
            && (self.block_named(path).is_none() || self.has_member(of, member))
            && let Some(it) = self.frames.means(path)
        {
            // (a member alone, from a table that shows it under its own name)
            let con = self.globals.looks().con_of(of, member);
            let shows = |(table, spelling): &(Arc<ModuleExports>, String)| {
                let rows = self.asked.named(table, con.map_or(spelling, |_| member));
                Some(
                    rows.iter()
                        .find(|it| it.global == con.unwrap_or(of))?
                        .public,
                )
            };
