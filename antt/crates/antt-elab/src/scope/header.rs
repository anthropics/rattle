// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a file's header brings into scope for the whole file, and what the session is told of it.

use super::*;
use crate::elab::{HeaderSays, OfTheHeader as Of};
use antt_text::show::Behind;

/// What the scope of a term that a host hands over says of names ([`Scoper::told_of_a_guest`]). Each list is one that a text's header tells the session
/// ([`Scoper::tell_of_the_header`]).
#[derive(Clone, Debug, Default, PartialEq)]
pub(crate) struct Told {
    pub says: HeaderSays,
    pub heads: Vec<String>,
    pub names: Vec<(String, GlobalId)>,
    /// by text and module
    pub unlisted: Vec<Behind>,
    pub passes: Vec<(String, Passes)>,
    pub qualifiers: Vec<(String, String)>,
    pub covered: Vec<String>,
    pub patterns: Vec<(String, GlobalId)>,
    pub operators: WithFixities<GlobalId>,
    /// names that mean something else in the term, so that an own item of such a name is not written bare
    pub taken: Vec<String>,
    /// Items of the module that are lent under other names alone: the lent name, and the declared one. They go by names, not by rows, since the kernel hides a promised definition from the walk
    /// and may yet refuse it.
    pub renamed: Vec<(String, String)>,
}

type ByName<T> = Vec<(String, T)>;

impl Told {
    /// What holds both in this scope and in `other`: a way to write something counts if both have it, and a spelling is taken if either takes it.
    pub(crate) fn and(mut self, other: &Told) -> Told {
        let either = |mine: &mut Vec<String>, theirs: &[String]| {
            mine.extend_from_slice(theirs);
            mine.sort();
            mine.dedup();
        };
        // (a word that is a qualifier in one scope alone may be an item's name in the other, so it is marked as a name)
        let alone = |of: &Told, not_of: &Told| {
            let heads = of.heads.iter().filter(|head| !not_of.heads.contains(head));
            Vec::from_iter(heads.map(|head| (Of::AsAName, head.clone())))
        };
        let alone = [alone(&self, other), alone(other, &self)].concat();
        (self.says.spellings).extend_from_slice(&other.says.spellings);
        (self.says.words).extend(other.says.words.iter().cloned().chain(alone));
        (self.says.openers).extend_from_slice(&other.says.openers);
        self.says.sort();
        either(&mut self.heads, &other.heads);
        either(&mut self.covered, &other.covered);
        either(&mut self.taken, &other.taken);
        // (what only one of the two leaves unlisted is listed)
        let has = |all: &[Behind], it: &Behind| {
            let from = all.partition_point(|of| (&of.text, &of.module) < (&it.text, &it.module));
            let alike = |of: &&Behind| (&of.text, &of.module) == (&it.text, &it.module);
            all[from..].iter().take_while(alike).any(|of| of == it)
        };
        let list = |of: &Told, beside: &Told| {
            let (mut names, mut passes) = (of.names.clone(), of.passes.clone());
            let alone = |it: &&Behind| !has(&beside.unlisted, it);
            let mut theirs: TextMap<&str, Vec<&str>> = Default::default();
            for (name, _) in beside.names.iter().filter(|_| !of.unlisted.is_empty()) {
                if let Some((text, _)) = name.rsplit_once('.') {
                    theirs.entry(text).or_default().push(name);
                }
            }
            for it in of.unlisted.iter().filter(alone) {
                // (only what the other has too is kept below)
                let few = theirs.get(&*it.text).map_or(&[][..], |all| &all[..]);
                let behind_it = beside.unlisted.binary_search_by(|of| of.text.cmp(&it.text));
                let listed = match behind_it.is_err() && few.len() < it.items.places() {
                    true => it.listed_among(few.iter().copied()),
                    false => Vec::from_iter(it.listed()),
                };
                for (text, g) in listed {
                    passes
                        .extend((!it.passes.is_empty()).then(|| (text.clone(), it.passes.clone())));
                    names.push((text, GlobalId(g)));
                }
            }
            passes.sort_by(|a, b| a.0.cmp(&b.0));
            (names, passes)
        };
        let (their_names, their_passes) = list(other, &self);
        (self.names, self.passes) = list(&self, other);
        let theirs: TextSet<_> = their_names.iter().collect();
        let passes = |of: &[(String, Passes)], name: &str| {
            let at = of.binary_search_by(|it| (*it.0).cmp(name));
            at.ok().map(|at| of[at].1.clone())
        };
        let alike = |name: &str| passes(&self.passes, name) == passes(&their_passes, name);
        (self.names).retain(|it| theirs.contains(&it) && alike(&it.0));
        self.unlisted.retain(|it| has(&other.unlisted, it));
        let theirs: TextSet<_> = other.renamed.iter().collect();
        self.renamed.retain(|it| theirs.contains(&it));
        self.qualifiers.retain(|it| other.qualifiers.contains(it));
        self.patterns.retain(|it| other.patterns.contains(it));
        let named = |g: GlobalId| {
            self.names.iter().any(|it| it.1 == g) || self.unlisted.iter().any(|it| it.has(g.0))
        };
        (self.operators).retain(|it| other.operators.contains(it) && named(it.0));
        self
    }
}

impl<'a, 't> Scoper<'a, 't> {
    /// What [`Admit::brought`] is told; `decls` are the file's declarations. It goes by the file's TEXT alone, so that it is
    /// one answer for the whole file, whenever a text is printed. Left out: what an `open` brings (it stands at the top
    /// level or in a `module _` body, and names what it brings), and what a declaration there would declare. Such a
    /// declaration is refused, but its name is entered, and the file's own names are looked up first.
    /// `also`: names that count as brought though no line asks for them. `unlisted`: as for [`written_behind`].
    pub(super) fn brought_for_good(
        &self,
        decls: &[DeclId],
        also: Vec<(String, GlobalId)>,
        mut unlisted: Option<&mut Unlisted<'_>>,
    ) -> (ByName<GlobalId>, ByName<Passes>) {
        let taken: TextSet<&str> = self.taken_among(decls, false).into_iter().collect();
        let mut names = self.header().imports.asked_alone();
        names.extend(also);
        names.retain(|(s, _)| !taken.contains(&s.as_str()));
        let mut passes = self.header().imports.passing();
        // What a module has that the header brings under a qualifier, `Q.x`. The header's own checks see to it that `Q`
        // names one module ([`Self::qualifier_is_new`]). Left out: a row that a member of an item spelled `Q` covers, and one that denotes
        // several things (constructors that share a spelling). (The display sorts the ways: `antt_text::show::Ways`.)
        //
        // And what stands behind a module that such a module's table has a row for, `Q.AA.x` after `pub use lib.A as AA`, and so on through a chain of
        // them. Each table is taken as the reader of a path takes it ([`Self::module_below`]): the file's own view of the module if
        // the file holds it, else the row's, which is the view from outside.
        let taken = self.taken_before_a_dot(decls);
        for (q, table) in self.header().qualifiers.sorted() {
            if taken.contains(&q.characters()) {
                continue;
            }
            let behind = self.behind_a_qualifier(q.characters(), table, unlisted.as_deref_mut());
            let passing = behind.iter().filter(|b| !b.passes.is_empty());
            passes.extend(passing.map(|b| (b.path.clone(), b.passes.clone())));
            names.extend(behind.into_iter().map(|b| (b.path, b.item)));
        }
        passes.sort_by(|a, b| a.0.cmp(&b.0));
        (names, passes)
    }

    /// What can be written behind `q`, a name for the module of `table`.
    pub(super) fn behind_a_qualifier(
        &self,
        q: &str,
        table: &Arc<ModuleExports>,
        unlisted: Option<&mut Unlisted<'_>>,
    ) -> Vec<Reached> {
        // (Not into a part, nor into a plug-in's module: any question to a table that has syntax counts as going through all of it, [`Asked::of`], whether
        // or not a report prints anything, and nothing would hold that to the row that led there.)
        let below = |from: &ModuleExports, row: &ModuleRow| {
            let a_file = self.plugins.leave_to_a_file(&row.table.module);
            let seen = a_file.then(|| match self.held(&row.table.module) {
                _ if row.table.block_in > 0 => self.as_this_file_sees(&row.table),
                Some(Ok(own_view)) => Arc::clone(own_view),
                _ => Arc::clone(&row.table),
            });
            Some(self.behind_the_row(from, row, seen?))
        };
        // (the item beside a module's name is looked at whatever rows the module has, since a file is not held to all of them)
        let asked = |table: &ModuleExports, beside: Option<GlobalId>| {
            self.asked.behind_a_qualifier(table);
            _ = beside.map(|item| self.fields_or_constructors(item));
        };
        // (the item that is spelled like the module)
        let beside = self.shared(q);
        let covers = |item: GlobalId, row: &Import| self.covers(item, row);
        let table = (table, false);
        // (only a file that prints something is held to the rows that lead to these items)
        self.globals.marks().for_what_is_printed(|| {
            let all = &|_| true;
            written_behind((q, beside), table, &asked, &below, all, &covers, unlisted)
        })
    }

    /// The header has brought its constructors. A name that they share with the file's is the file's from now on, with their fixity.
    pub(super) fn share_constructors_with_the_header(&mut self) {
        let shares = |it: &&str| {
            (self.shares_with_the_header(it) && !self.a_line_waits_with(it))
                && !self.frames[FILE].shared.contains_key(*it)
                && !self.rows().any(|row| row.public && row.spelling == *it)
                && !(self.module_rows()).any(|row| takes_the_name(it, &row.spelling))
                && self.own_child_named(it).is_none()
        };
        let all = self.frames[FILE].below.sorted_where(shares);
        for (name, at) in Vec::from_iter(all.map(|it| (*it.0, it.1[0].0))) {
            if let Some(fixity) = self.fixity_brought(name) {
                let own = self.frames[self.frames.top()].fixities.get(name).copied();
                (self.errors).extend(own.and_then(|own| self.restates(fixity, own).err()));
                let at = own.map_or(at, |it| it.1);
                (self.frames).declare_fixity(name.to_string(), fixity, at, &mut self.ops);
            }
            // (a refused line may have the name)
            if self.lookup_blocks(name).is_none() {
                let fixity = self.frames.fixity(self.frames.top(), name);
                (self.frames).share((FILE, name), (fixity, [true, false]), &mut self.ops);
                self.frames.is_declared_in_the_sections(name);
            }
        }
    }

    /// The fixity with which the header brought `name`. None for a closed operator, whose fixity is never read.
    fn fixity_brought(&self, name: &str) -> Option<Fixity> {
        (self.header().imports.fixity(name)).filter(|_| layers::takes_a_fixity(name))
    }

    /// [`Self::fixity_brought`], if the file's constructors share `name`.
    pub(super) fn shared_fixity(&self, name: &str) -> Option<Fixity> {
        let shared = self.frames[FILE].shared.contains_key(name) || self.a_line_waits_with(name);
        (self.fixity_brought(name)).filter(|_| shared && self.shares_with_the_header(name))
    }

    /// Refuses the fixity `own`, which is given to the shared name at `at`, unless it is the one that was `brought`.
    pub(super) fn restates(&self, brought: Fixity, (own, at): (Fixity, TokIx)) -> SResult<()> {
        match brought == own {
            true => Ok(()),
            false => self.finds_cold(self.span(at), |s| {
                crate::matter::scope::Finding::FixityOfASharedConstructor {
                    name: s.named_at(at),
                    brought: Self::fixity_declared(Some(brought)).expect("given"),
                }
            }),
        }
    }

    /// Whether the file declares constructors alone under `name`, and the header brings some, or may yet.
    fn shares_with_the_header(&self, name: &str) -> bool {
        use layers::Takes::{Constructor, Declaration};
        let (header, all) = (&self.header().imports, self.frames[FILE].below.get(name));
        let takes = |so| all.is_some_and(|all| all.iter().any(|it| it.1 == so));
        (self.shares_names && takes(Constructor) && !takes(Declaration))
            && (matches!(header.denotes(name), Some(Visible::Cons(_)))
                && header.is_asked_for(name, false)
                || self.a_line_waits_with(name))
    }

    fn a_line_waits_with(&self, name: &str) -> bool {
        let mut all = (self.waiting_lines.iter()).flat_map(|it| it.0.leaves(false, false));
        all.any(|it| self.last_name(it.local()) == name)
    }

    /// The texts `Q.x` that mean a member of an item `Q` and not the `x` of the module that the header brings under the same spelling
    /// ([`Self::covered_names`]); and the bare names that constructors share with those that lines bring, which do not say which one is meant.
    pub(crate) fn covered_for_good(&self) -> Vec<String> {
        let waiting = (self.waiting_lines.iter()).flat_map(|it| it.0.leaves(false, false));
        let waiting = (waiting.map(|it| self.last_name(it.local())))
            .filter(|it| self.shares_with_the_header(it));
        let shared = self.frames.outward().flat_map(|(_, f)| {
            let all = f.shared.sorted();
            (all.filter(|it| it.1.1 || f.names.contains_key(it.0))).map(|it| &**it.0)
        });
        (self.covered_names().iter())
            .flat_map(|c| {
                let head = &c.spelling;
                c.names.iter().map(move |x| format!("{head}.{x}"))
            })
            .chain(shared.chain(waiting).map(String::from))
            .collect()
    }

    /// What the header and the text's paths are warned of, in the order of the places. To be asked once the whole text is read and before [`Self::asked`], which hands over what was asked of
    /// other modules' tables and empties the list. A module that is all header asks those tables for the covered names here and nowhere else, so without this its cached file would
    /// outlive an edit that changes them.
    pub(crate) fn header_warnings(&self) -> Vec<HeaderWarning> {
        let mut covered = self.covered_names();
        // (a name may be read more than once)
        covered.extend(self.covered_on_the_way.borrow().iter().cloned());
        covered.sort_by(|a, b| {
            (a.at.start, a.at.end, &a.spelling, &a.names).cmp(&(
                b.at.start,
                b.at.end,
                &b.spelling,
                &b.names,
            ))
        });
        covered.dedup();
        (covered.into_iter().map(HeaderWarning::Covered)).collect()
    }

    /// A path of this text has come to `table`, another module's, which has under `head` an item and the row `row` that denotes a module, and goes on by the one name `member`, a
    /// member of the item, which is what the path then means. What the reader is warned of, if the module has that name too, as another thing
    /// ([`Self::covers`]). `seen`: the module's table as the path would go on by it. `path`: the path as it is written, up to `head`, and whether it stands behind `package`. `at`: where it
    /// stands.
    pub(super) fn covered_behind(
        &self,
        (table, row, seen): (&ModuleExports, &ModuleRow, &ModuleExports),
        (head, member): (&str, &str),
        (path, rooted): (String, bool),
        at: Span,
    ) -> Option<Covered> {
        let [item] = self.asked.named(table, head)[..] else {
            return None;
        };
        let there = self.asked.named(seen, member);
        (there.iter().any(|r| self.covers(item.global, r))).then(|| Covered {
            at,
            spelling: path,
            module: self.as_a_warning_says(&row.table.module),
            names: vec![member.to_string()],
            through: Some(self.as_a_warning_says(&table.module)),
            rooted,
        })
    }

    /// The walk was the reading of the name at `at`: what it met covered on its way is warned of there. Only a reader of names says this ([`Asked::was_the_reading_of`]).
    pub(super) fn what_the_walk_met_covered_stands_at(&self, at: Span) {
        if let Some(covered) = self.covered_by_the_walk.borrow_mut().take() {
            (self.covered_on_the_way.borrow_mut()).push(Covered { at, ..covered });
        }
    }

    /// What the shared spelling `q` covers.
    pub(super) fn covered_under(&self, q: &str, shared: &(GlobalId, Span)) -> Option<Covered> {
        let table = (self.frames.qualifier(q)).filter(|_| self.shared(q) == Some(shared.0))?;
        self.covered_in(table, q, shared)
    }

    pub(super) fn covered_in(
        &self,
        table: &Arc<ModuleExports>,
        q: &str,
        (item, at): &(GlobalId, Span),
    ) -> Option<Covered> {
        let names = self.covered_by(*item, &self.as_this_file_sees(table));
        (!names.is_empty()).then(|| Covered {
            at: *at,
            spelling: q.to_string(),
            module: self.as_a_warning_says(&table.module),
            names,
            through: (self.holds_the_block(table)).then(|| self.as_a_warning_says(table.home())),
            rooted: false,
        })
    }

    /// What the header's shared spellings cover ([`Covered`]), in the order of the places.
    fn covered_names(&self) -> Vec<Covered> {
        let shared = self.frames.lines().flat_map(|it| it.shared.sorted());
        let mut covered = Vec::from_iter(shared.filter_map(|it| self.covered_under(it.0, it.1)));
        covered.sort_by_key(|c| (c.at.start, c.at.end));
        covered
    }

    /// The qualifiers of the header that [`Self::brought_for_good`] goes through, each with the whole name of its module: those from which a path that
    /// is pasted into the file goes down the `mod` lines. So not a qualifier whose line comes to its module through a row: from such a one a path goes down only
    /// where the file could also write the module's own whole path, which is not known here. (A named block has no children, so it is always kept.)
    fn qualifiers_for_good(&self, decls: &[DeclId]) -> Vec<(String, String)> {
        let taken = self.taken_before_a_dot(decls);
        (self.header().qualifiers.sorted())
            .filter(|(q, _)| !taken.contains(&q.characters()))
            .filter(|(_, table)| table.taken_at.is_empty() || self.holds_the_block(table))
            .filter(|(q, table)| {
                table.block_in > 0
                    || !(self.header().through_rows.iter()).any(|(through, _)| through == q)
            })
            .map(|(q, table)| (q.to_string(), table.module.clone()))
            .collect()
    }

    /// Spellings that the file may be able to write and antt does not print by: `lib.A.x`, by the whole name of a module that a `use` line names; if `mounted`,
    /// with the path at which the file's mounts put the library in place of its name, where that is another. They are candidates for [`Self::named_on_a_line`], which tests each. Left out, as in [`Self::brought_for_good`]: those
    /// whose first segment a declaration or an `open` line anywhere in the file takes.
    pub(super) fn written_the_long_way(
        &self,
        (decls, mounted): (&[DeclId], bool),
        sealed: &dyn Fn(GlobalId) -> bool,
    ) -> Vec<(String, OnALine)> {
        let taken = self.taken_before_a_dot(decls);
        let free =
            |path: &str| !taken.contains(&path.split('.').next().expect("a name has a segment"));
        // (Only sealed definitions whose row gives the right to unfold. Those are few, and the test of each spelling looks through the modules that the header names.)
        let rows = |behind: String, table: &ModuleExports| -> Vec<(String, OnALine)> {
            let names = self.asked.all_of(table).some_names();
            let all = (names.not_on_a_shelf().iter()).chain(names.sealed_on_the_shelf(true));
            let all = all.filter(|row| row.unfold && sealed(row.global));
            // (where the path leads to another table, it takes the item to tell whether that has it too)
            let leads_here = std::cell::LazyCell::new(|| {
                let (to, _) = self.module_path(Dotted::plain(&format!("{behind}._")))?;
                Some(to.module == table.module)
            });
            let late = names.late().filter(|it| it.row.unfold);
            let late = late.filter_map(|it| match it.found.get() {
                Some((row, _)) => sealed(row.global).then_some((row, Ok(row.global))),
                None if (*leads_here)? => Some((&it.row, Err(it.of.0.clone()))),
                None => (self.asked.named(table, &it.row.spelling).pop())
                    .map(|row| (row, Ok(row.global))),
            });
            let mut all = Vec::from_iter(all.map(|row| (row, Ok(row.global))).chain(late));
            all.sort_by_key(|it| &it.0.spelling);
            (all.into_iter())
                .map(|(row, it)| (format!("{behind}.{}", row.spelling), it))
                .collect()
        };
        let mut names = Vec::new();
        for (whole, table) in self.taken_from.of_files() {
            let path = match mounted {
                true => self.mounts.written(whole),
                false => whole.into(),
            };
            if free(&path) && mounted == (path != whole) {
                names.extend(rows(path.into_owned(), table));
            }
        }
        names
    }

    /// What [`Admit::can_stand_on_a_line`] is told: of `names`, which are the sealed among what [`Admit::brought`] was told and [`Self::written_the_long_way`],
    /// those that pass the tests of [`Self::unfolded`]. (Asked when the header has been read, with no block of the file open. What the blocks around a group bind
    /// is told with the group: [`Admit::blocks_bind`].)
    pub(super) fn named_on_a_line(&self, names: &[(String, OnALine)]) -> Vec<(String, OnALine)> {
        let unmarked = self.globals.looks().for_words_and_the_editor();
        #[expect(
            clippy::disallowed_methods,
            reason = "the list goes to the unfolding help alone, which is shown only when a declaration is refused"
        )]
        let is_def = |g: GlobalId| unmarked.get(g).kind.may_be_unfolded();
        let from_below = |g: GlobalId| {
            let home = self.homes.get(&self.globals.file_of(g));
            (home.zip(self.module_name.as_deref()))
                .is_some_and(|(home, here)| ModuleExports::seen_whole_from(home, here))
        };
        (names.iter())
            .filter_map(|(spelling, told)| {
                let Ok(told) = told else {
                    return Some((spelling.clone(), told.clone()));
                };
                // (the definition that the line would take the spelling for, and whether its row lets this file unfold it)
                let (g, may) = match self.module_path(Dotted::plain(spelling)) {
                    Some((exports, rest)) => {
                        let named = self.asked.named(&exports, rest);
                        let row = named.iter().find(|i| is_def(i.global))?;
                        (row.global, row.unfold)
                    }
                    // (a dotted spelling that is no module's path here cannot be written: say, a whole name behind a `use`d name that is
                    // spelled like its library)
                    None if spelling.contains('.') => return None,
                    None => (*told, self.may_unfold.contains(told)),
                };
                (g == *told && is_def(g) && (may || from_below(g)))
                    .then(|| (spelling.clone(), Ok(g)))
            })
            .collect()
    }

    /// The spellings that a declaration or an `open` line takes anywhere in the file, whose declarations are `decls`: at the top level,
    /// in a `module _` body or in a `mutual` block. Of a host's term: what the host has bound around it.
    fn taken_anywhere(&self, decls: &[DeclId]) -> Vec<&str> {
        self.taken_among(decls, true)
    }

    /// `in_blocks`: in named blocks too. (A printer knows where their names hold.)
    fn taken_among(&self, decls: &[DeclId], in_blocks: bool) -> Vec<&str> {
        let waiting = (self.waiting_lines.iter()).flat_map(|it| it.0.leaves(false, false));
        let all = self.toks.in_blocks.get().map_or(&[][..], |it| it);
        let inside = |t: &TokIx| all.binary_search_by_key(t, |it| it.0);
        let taken = (self.taken(decls, true).into_iter())
            .filter(|t| in_blocks || !inside(t).is_ok_and(|k| all[k].1.contains('.')))
            .chain(waiting.map(|leaf| leaf.local()))
            .filter_map(|tok| self.text(tok).rsplit('.').next());
        let variables = self.locals.iter().filter_map(|it| it.name.as_deref());
        taken.chain(self.lent()).chain(variables).collect()
    }

    /// What is taken outside the named blocks, and the names of the outermost of them.
    fn taken_before_a_dot(&self, decls: &[DeclId]) -> TextSet<&str> {
        let all = self.toks.in_blocks.get().map_or(&[][..], |it| it);
        let blocks = all.iter().filter(|it| it.2.0 && !it.1.contains('.'));
        let blocks = blocks.map(|it| &*it.1);
        (self.taken_among(decls, false).into_iter().chain(blocks)).collect()
    }

    /// The spellings that a host lends or opens for its term, variables apart, the first name of each dotted path that it lends with no owner, and the names that it refuses.
    fn lent(&self) -> impl Iterator<Item = &str> {
        (self.frames.spellings()).chain(self.names_alone.iter().map(String::as_str))
    }

    /// The spellings that a declaration takes there. They are names of the module; what an `open` line brings is not.
    pub(super) fn declared_anywhere(&self, decls: &[DeclId]) -> Vec<&'a str> {
        let taken = self.taken(decls, false);
        taken.into_iter().map(|tok| self.text(tok)).collect()
