// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which `unfolding` line does this declaration need? (spec §4.14, "What a refusal asked for".)
//!
//! A refusal holds, as data, the abstract definitions that it waited on ([`Related::Abstract`]). The session tries them: it
//! runs the declaration again with those names added to its `unfolding` line, through the elaboration and the kernel's check, as
//! a unit that does not stay ([`Elaborating::begin_unit`]), which is how a probe is judged ([`Elaborating::judge_the_probes`]).
//! The verdict is that of the text as written. What the runs find is a report.

use super::{DeclReport, Elaborating, ScopedKind, Status, Toks};
use crate::ast::GlobalId;
use crate::elab::KernelRef;
use crate::elab::error::{ElabError, ElabErrorKind, Related};
use crate::report::{
    Asked, HelpOutcome, LineName, MOST_LED_TO, SHORT_TRIALS, TRIAL_RUNS, TRIAL_SHARE,
    TRIALS_OF_A_TACTIC, UnfoldingHelp, WithUseLines, may_be_a_native_operation,
};
use crate::scope::GlobalTable;
use crate::scope::Scoped;

/// The kernel names of the abstract definitions that `refused`'s first error waited on.
pub(in crate::session) fn asked_by(refused: &DeclReport) -> Vec<String> {
    let Some(first) = refused.errors.first() else {
        return Vec::new();
    };
    (first.related.iter())
        .filter_map(|r| match r {
            Related::Abstract { definition } => Some(definition.clone()),
            _ => None,
        })
        .collect()
}

/// Whether `refused`'s first error names `omega` for a fact about numbers.
fn names_omega(refused: &DeclReport) -> bool {
    use crate::matter::reason::{Clause, Kinds};
    use crate::matter::{Matter, type_mismatch::Finding};
    let found = refused.errors.first().and_then(|e| e.message.matter());
    matches!(found, Some(Matter::TypeMismatch(found))
        if matches!(&**found, Finding::OfATerm { reason, .. }
            if reason.0.iter().any(|said| matches!(said, Clause::OfTheseKinds { kinds: Kinds::AFactAboutNumbers { .. } }))))
}

/// [`UnfoldingHelp::under_what_is_shown`]
fn the_types_show_no_operation(refused: &DeclReport, shut: &[Asked]) -> bool {
    use crate::matter::{Matter, ShownTerm, type_mismatch::Finding};
    let operations = || (shut.iter()).filter(|it| may_be_a_native_operation(&it.definition));
    let shows = |shown: &ShownTerm| match shown {
        ShownTerm::Term(term) | ShownTerm::Clipped(term, _) => operations().any(|it| {
            // (what stands as its author wrote it is text alone)
            let name = it.declared_as.as_deref().unwrap_or_default();
            antt_text::show::items_shown(term).any(|item| item == it.definition)
                || (shown.print()).contains(name.trim_matches(antt_text::atoms::HOLE))
        }),
        ShownTerm::NotWritten(_) => true,
    };
    let found = refused.errors.first().and_then(|e| e.message.matter());
    matches!(found, Some(Matter::TypeMismatch(found))
        if matches!(&**found, Finding::OfATerm { expected, actual, .. } if !shows(expected) && !shows(actual)))
}

/// `words` with each metavariable bare: `?0` for `(?0 * *)`. A metavariable is shown applied to a `*` for each proposition symbol that was
/// assumed where it was made, which is one more for each definition that a trial run adds to the line. So two refusals that differ in
/// that alone say the same.
fn blanks_bare(words: &str) -> String {
    let mut out = String::with_capacity(words.len());
    let mut rest = words;
    while let Some(at) = rest.find('?') {
        let (before, from) = rest.split_at(at);
        out.push_str(before);
        let name = 1 + from[1..].bytes().take_while(u8::is_ascii_digit).count();
        let stars = from[name..].len() - from[name..].trim_start_matches(" *").len();
        // (only what is all stars: `(?0 * x)` stays)
        let closed = out.ends_with('(') && from[name + stars..].starts_with(')');
        match (name > 1 && stars > 0, closed) {
            (true, true) => {
                out.pop();
                out.push_str(&from[..name]);
                rest = &from[name + stars + 1..];
            }
            _ => {
                out.push_str(&from[..name]);
                rest = &from[name..];
            }
        }
    }
    out.push_str(rest);
    out
}

/// [`WithUseLines`] for a line that has `written` already and to which the last run added `added`. `None`: a name of `written` could not be read
/// off the text, something that was added has neither a name here nor a row to tell its module by, its module is one that the header
/// brings in under a name already (which is hidden where the line stands, or antt would have written it), or the names have run
/// out. `free`: the names that the new lines can take ([`crate::scope::Admit::free_for_a_use_line`]), each with the module that has it; a module
/// of the header's stands there with an empty name. A module that has none is given the first that is left, and keeps it.
fn with_use_lines(
    written: &[Option<String>],
    added: &[Asked],
    free: &mut [(String, Option<String>)],
) -> Option<WithUseLines> {
    // the modules of what has no name here, in the order in which they are met
    let mut modules: Vec<&str> = Vec::new();
    for a in added.iter().filter(|a| a.written_as.is_none()) {
        let module = a.module()?;
        if !modules.contains(&module) {
            modules.push(module);
        }
    }
    let of_the_header =
        |m: &&str| (free.iter()).any(|(name, of)| name.is_empty() && of.as_deref() == Some(*m));
    if modules.iter().any(of_the_header) {
        return None;
    }
    let left = free.iter().filter(|(_, of)| of.is_none()).count();
    let has_one = |m: &&str| free.iter().any(|(_, of)| of.as_deref() == Some(*m));
    if left < modules.iter().filter(|m| !has_one(m)).count() {
        return None;
    }
    let under: Vec<String> = (modules.iter())
        .map(|m| {
            let at = (free.iter().position(|(_, of)| of.as_deref() == Some(*m)))
                .or_else(|| free.iter().position(|(_, of)| of.is_none()))
                .expect("counted above");
            free[at].1 = Some(m.to_string());
            free[at].0.clone()
        })
        .collect();
    let written: Vec<String> = written.iter().cloned().collect::<Option<_>>()?;
    let mut names: Vec<LineName> = written.into_iter().map(LineName::Here).collect();
    for a in added {
        names.push(match &a.written_as {
            Some(here) => LineName::Here(here.clone()),
            None => LineName::Behind {
                of: modules.iter().position(|m| Some(*m) == a.module())?,
                declared: a.declared_as.clone()?,
            },
        });
    }
    let of_the_header = (free.iter())
        .filter(|(name, _)| name.is_empty())
        .filter_map(|(_, of)| of.clone())
        .collect();
    Some(WithUseLines::new(
        (modules.iter().zip(under)).map(|(m, under)| (m.to_string(), under)),
        names,
        of_the_header,
    ))
}

impl Elaborating {
    /// The row of the abstract definition whose kernel name is `definition`, if the table has one, and what is said of it to
    /// the user. The body must be here: a lower step may have left it out.
    #[expect(
        clippy::disallowed_methods,
        reason = "asked in a run of a group that is refused. If a later run admits the group, the answer is dropped; the answer goes into no record, and a module's kept refusals, which hold it, rest on all that lies below"
    )]
    fn asked(&self, definition: &str) -> (Option<GlobalId>, Asked) {
        // (at the group's place; listed nowhere, for the reason above)
        let unlisted = crate::incr::Recorder::default();
        let seen = crate::elab::seen::Seen::new(&self.table, &self.globals, &unlisted);
        let mounted = seen.whole_by_the_mounts(definition);
        let none = Asked {
            definition: definition.to_string(),
            behind_package: (mounted.split_once('.'))
                .is_some_and(|(first, _)| seen.hides_a_library(&self.place_here(), first)),
            mounted: Some(mounted).filter(|it| it != definition),
            declared_as: None,
            written_as: None,
            may_unfold: false,
            left_out: false,
        };
        let Some(c) = self.globals.lookup(definition) else {
            return (None, none);
        };
        // (such a refusal gets no record, so what is looked at here is no read of anybody's)
        let row = (self.table).row_that_is(&[KernelRef::Sealed(c), KernelRef::Def(c)]);
        let Some((g, row)) = row.filter(|it| it.1.opens_by().is_some()) else {
            return (None, none);
        };
        let at_home = crate::elab::at_home(definition, &row.name, &self.kernel_prefix);
        // (through a row for its module it is named in that module's own table, and unfolds as it was declared to)
        let through_a_row = || match seen.out_of_reach(definition)? {
            antt_text::show::Spelling::Through(path)
                if self.sealed_as.is_some()
                    && row.unfoldable
                    && !row.private
                    && seen.passed_on_by(definition).is_none() =>
            {
                let path = seen.by_the_mounts(&path);
                let first = path.split('.').next()?;
                Some(match seen.hides_a_library(&self.place_here(), first) {
                    true => crate::names::written_behind_package(&path),
                    false => crate::names::shown(&path).into_owned(),
                })
            }
            _ => None,
        };
        // (a lower build step drops a body that no `unfoldable pub use` passes on, so no trial run could open it)
        let left_out =
            (self.table.by_need_if_any()).is_some_and(|it| it.left_out(&self.globals, c));
        let mut written_as = (self.written_here(definition, &row.name, c)).or_else(through_a_row);
        // (of a named block: by the name that a line gives it, or its whole path; no `use` line is made up for it)
        if row.name.contains('.') && written_as.is_none() && (at_home || row.unfoldable) {
            let none_passed = Default::default();
            let place = self.place_here();
            let way = seen.out_of_reach(definition);
            // (a line's name may come by a row that has no right to unfold; the item's own path has it, if that leads there)
            let by_a_line = seen.by_a_line_that_passes(&place, (c, definition), &none_passed);
            let by_a_line = by_a_line.filter(|_| at_home || way.is_some());
            let kept = row.private && self.table.keeps_from_here(definition, &row.name, row.kind);
            let whole = &*seen.by_the_mounts(match &way {
                Some(antt_text::show::Spelling::Through(path)) => path,
                _ => definition,
            });
            written_as = match by_a_line {
                Some(name) => Some(crate::names::shown(&name).into_owned()),
                None if kept || way.as_ref().is_some_and(|it| it.is_out_of_reach()) => {
                    return (Some(g), none);
                }
                None if none.behind_package => Some(crate::names::written_behind_package(whole)),
                None => Some(crate::names::shown(whole).into_owned()),
            };
        }
        let asked = Asked {
            declared_as: Some(row.name.to_string()),
            written_as,
            may_unfold: at_home || row.unfoldable && !left_out,
            left_out: !at_home && row.unfoldable && left_out,
            ..none
        };
        (Some(g), asked)
    }

    /// What a refusal asks for is untouched. Only if it asks for nothing, a line tells what it guesses and the text can name on an `unfolding` line.
    pub(in crate::session) fn tell_the_guess(&self, it: &mut ElabError) {
        let asks = (it.related.iter()).any(|it| matches!(it, Related::Abstract { .. }));
        let named = |whole: &String| {
            let (row, mut asked) = self.asked(whole);
            // (its own path serves with no `use` line)
            if asked.written_as.is_none() && !self.no_path_leads_to(whole) {
                let path = asked.mounted.as_deref().unwrap_or(whole);
                asked.written_as =
                    (!asked.behind_package).then(|| crate::names::shown(path).into());
            }
            let (name, c) = (asked.declared_as.as_ref()?, self.table.get(row?).opens_by());
            // (of what a block keeps out of reach, only a spelling that the scope checker has passed is known to have the right)
            let kept = name.contains('.') && self.no_path_leads_to(whole);
            let sure = !kept || self.written_here(whole, name, c?).is_some();
            let may = sure && asked.may_unfold && asked.written_as.is_some();
            may.then(|| super::found::asked_for(&asked))
        };
        let mut definitions = Vec::new();
        it.related.retain(|it| match it {
            Related::Guessed { definition } => {
                !asks && named(definition).map(|it| definitions.push(it)).is_some()
            }
            _ => true,
        });
        if !definitions.is_empty() {
            let added = crate::matter::Added::SealedHere { definitions };
            (it.message).adding(|| Some(added.clone()), |message| added.apply(message));
        }
    }

    /// If `definition` is an `abbrev` with an `unfolding` line, and this module may unfold and can name all that the line opens: [`Self::asked`] of those.
    #[expect(
        clippy::disallowed_methods,
        reason = "asked in a run of a group that is refused, as in `asked`: the answer goes into no cache"
    )]
    fn asked_by_its_line(&self, definition: &str) -> Option<Vec<(GlobalId, Asked)>> {
        let ty = self.globals.def(self.globals.lookup(definition)?)?.ty;
        let symbol = |s| Some(self.globals.def(s)?.name.clone());
        let may_be_named = |it: &str| match self.asked(it) {
            (Some(g), asked) if asked.may_unfold => {
                let hidden =
                    self.table.whether_it_waits_or_not(g).private || self.no_path_leads_to(it);
                (!hidden || asked.written_as.is_some()).then_some((g, asked))
            }
            _ => None,
        };
        let (ts, it) = (self.globals.terms(), (definition, ty));
        crate::elab::unfold::unfolds_with_its_line(ts, it, &|_| false, &symbol, &may_be_named)
    }

    /// [`Self::asked`] of the first bundle that the header brings by name and that opens `definition`.
    #[expect(
        clippy::disallowed_methods,
        reason = "asked in a run of a group that is refused, as in `asked`: the answer goes into no cache"
    )]
    fn asked_by_a_bundle(
        &mut self,
        definition: &str,
        scope: &mut GlobalTable,
    ) -> Option<(GlobalId, Asked)> {
        let kind = |g: &GlobalId| self.table.whether_it_waits_or_not(*g).kind;
        let names = self.sealed_as.iter().flat_map(|it| it.iter());
        let rows = (names.filter(|it| !it.0.contains('.'))).filter_map(|it| it.1.clone().ok());
        let lists = Vec::from_iter(rows.filter(|g| kind(g) == crate::scope::GlobalKind::Bundle));
        lists.first()?;
        self.between_units(|it| it.enter_the_rows(&lists, Some(scope)));
        let sealed = self.globals.lookup(definition)?;
        lists.into_iter().find_map(|g| {
            let list = self.table.whether_it_waits_or_not(g).opens_by()?;
            crate::by_need::opens(&self.globals, list, sealed).then_some(())?;
            let (_, asked) = self.asked(&self.globals.def(list)?.name);
            (asked.may_unfold && asked.written_as.is_some()).then_some((g, asked))
        })
    }

    /// Whether the module that declares `definition` is out of the text's reach. (No read is recorded, as in [`Self::asked`].)
    fn no_path_leads_to(&self, definition: &str) -> bool {
        let unlisted = crate::incr::Recorder::default();
        let seen = crate::elab::seen::Seen::new(&self.table, &self.globals, &unlisted);
        seen.out_of_reach(definition).is_some()
    }

    /// Loads the bodies that a run with `rows` on its line can look through. (The kernel holds nothing of the group, so its unit can be closed meanwhile. Within another unit nothing is loaded, and a miss starts the check over.)
    fn open_for_a_line(&mut self, rows: &[GlobalId], scope: &mut GlobalTable) {
        self.between_units(|it| it.open_under((rows, &[]), Some(scope)));
    }

    fn between_units(&mut self, load: impl FnOnce(&mut Self)) {
        if self.loader.is_some() && self.units.len() == 1 {
            let reports = self.units[0].1;
            self.close_unit(true);
            load(self);
            // (the row mark is taken anew: the unit has filled no row yet, and the rows that just came must outlast an undo)
            self.begin_unit();
            self.units[0].1 = reports;
        }
    }

    /// [`UnfoldingHelp::leads_to`] for the refused `group`, from the definitions `named`. It goes by the kernel's lists of mentions, through every body that would
    /// unfold with all of them on the line.
    #[expect(
        clippy::disallowed_methods,
        clippy::disallowed_fields,
        reason = "asked in a run of a group that is refused, as in `asked`: the answer goes into no cache"
    )]
    fn led_to_from(
        &mut self,
        group: &str,
        mut named: Vec<GlobalId>,
        scope: &mut GlobalTable,
    ) -> Vec<Asked> {
        use antt_terms::globals::{DefBody, ItemRef};
        let sealed =
            |table: &crate::elab::Table, g: &GlobalId| table.whether_it_waits_or_not(*g).opens_by();
        let mut met: crate::hash::Set<u32> = (named.iter())
            .filter_map(|g| Some(sealed(&self.table, g)?.0))
            .collect();
        let mut found = Vec::new();
        while !named.is_empty() {
            self.open_for_a_line(&named, scope);
            let mut todo: Vec<_> = (named.drain(..))
                .filter_map(|g| sealed(&self.table, &g))
                .collect();
            while let Some(d) = todo.pop() {
                for item in self.globals.mentions_of(ItemRef::Def(d)) {
                    let &ItemRef::Def(next) = item else { continue };
                    let Some(def) = self.globals.def(next).filter(|_| met.insert(next.0)) else {
                        continue;
                    };
                    match def.body {
                        DefBody::Withheld => {
                            self.a_body_was_missed(group);
                            return Vec::new();
                        }
                        DefBody::Sealed => match self.asked(&def.name) {
                            (Some(_), asked) if asked.may_unfold && found.len() == MOST_LED_TO => {
                                return Vec::new();
                            }
                            (Some(g), asked) if asked.may_unfold => {
                                named.push(g);
                                found.push(asked);
                            }
                            // (another module's private definition stands in a body that this one may see only if that body's own line unfolds it)
                            (Some(g), _) if self.table.whether_it_waits_or_not(g).private => {
                                named.push(g)
                            }
                            _ => {}
                        },
                        _ => todo.push(next),
                    }
                }
