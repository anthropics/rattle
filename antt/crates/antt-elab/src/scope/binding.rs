// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Binding a local name, and what is noted of binders and of what they hide.

use super::*;

impl<'a, 't> Scoper<'a, 't> {
    /// The text of the group in hand binds a variable `name`: noted ([`Admit::binds`]), and noted apart if it hides what the header or an `open` line brings
    /// ([`Admit::rebinds`]). Also for a binder that a plug-in names (`crate::plugin::Scope::var`, `given_var`), which is no
    /// local of the scope checker's.
    pub(crate) fn note_binder(&mut self, name: &str) {
        if self.is_brought(name) {
            self.rebound.extend([name.to_string()]);
        }
        self.bound.names.insert(name.to_string());
    }

    /// Whether the header or an `open` line brings the spelling.
    pub(super) fn is_brought(&self, name: &str) -> bool {
        (self.brought)
            .binary_search_by(|s| s.as_str().cmp(name))
            .is_ok()
            || self.opened_names.contains(name)
    }

    /// A pattern binds the variable `name` at `at`: noted if the spelling means an item here, or is `rewrite` or `::` ([`Admit::patterns_read`]), once for each
    /// spelling in a group. (Where it means a variable, that is what is hidden, and nothing is said. Nor of a tactic, on which nobody means to match.)
    pub(super) fn note_what_a_pattern_hides(&mut self, name: &str, at: Span) {
        if self.lookup_local(name).is_some() {
            return;
        }
        let hides = match self.lookup_frames(name) {
            Some(Visible::Global(g)) => (self.globals.looks().get(g).kind == GlobalKind::Def
                && self.globals.file_of(g) != crate::session::PRIM_FILE)
                .then_some(Some(g)),
            None => Some(None),
            _ => None,
        };
        if let Some(hides) = hides {
            (self.if_unused).push((name.to_string(), at, hides, self.resolutions.len()));
        }
        let unmarked = self.globals.looks().for_words_and_the_editor();
        #[expect(
            clippy::disallowed_methods,
            reason = "the sentence is shown only when the declaration is refused"
        )]
        let what = match self.lookup_frames(name) {
            Some(Visible::Global(g)) => match unmarked.get(g).kind {
                GlobalKind::Def | GlobalKind::Lifted => "the definition",
                GlobalKind::Sort => "the data type",
                GlobalKind::Record => "the record type",
                GlobalKind::Set => "the ruleset",
                GlobalKind::Bundle => "the bundle",
                GlobalKind::Tactic(..) | GlobalKind::Con { .. } | GlobalKind::Field { .. } => {
                    return;
                }
            },
            Some(Visible::Where(_)) => "the `where` function",
            Some(Visible::Opened(_)) => "the opened field",
            // (`f n rewrite e = t`, `f (x :: xs) = t`)
            None if matches!(name, "rewrite" | "::") => {
                let way = crate::habits::way(name).expect("the table has it");
                let said = format!("the pattern `{name}` binds a new variable; {way}");
                return self.note(at, said, false);
            }
            Some(Visible::Cons(_) | Visible::Ambiguous(_)) | None => return,
        };
        let name = crate::names::shown(&name);
        let said = format!(
            "the pattern `{name}` binds a new variable, hiding {what} `{name}`: only a constructor can be matched"
        );
        self.note(at, said, false);
    }

    /// Notes `said` at `at`, once. `always`: [`PatternRead::always`].
    #[cold]
    pub(super) fn note(&mut self, at: Span, said: String, always: bool) {
        if !self.patterns_read.iter().any(|p| p.said == said) {
            self.patterns_read.push(PatternRead {
                at,
                said,
                there_only: false,
                always,
                of_a_constant: None,
                constructor: None,
            });
        }
    }

    /// The signatures at the file's top level that are marked `pattern`.
    pub(super) fn marked_here(&self) -> &[TokIx] {
        let marked = |mut d: DeclId| {
            let mut is = false;
            while let cst::Decl::Marked { mark, inner, .. } = self.whole.decl(d) {
                (is, d) = (is || matches!(mark, cst::Mark::Pattern), *inner);
            }
            match self.whole.decl(d) {
                cst::Decl::Sig { name, .. } if is => Some(*name),
                _ => None,
            }
        };
        (self.marked_here)
            .get_or_init(|| self.whole.file.iter().filter_map(|&d| marked(d)).collect())
    }

    /// The definition that an unused pattern variable `name` may have been meant to match, in words, and the definition that is to be a constant for that. It is the one that
    /// it `hides`; or a marked one that the file declares further down, that a module has from which the header takes such names, or that is in scope under a near spelling.
    pub(super) fn may_have_been_meant(
        &self,
        name: &str,
        hides: Option<GlobalId>,
    ) -> Option<(String, Option<GlobalId>)> {
        use crate::names::shown;
        let here = self.marked_here();
        if hides.is_some() {
            // (`n` or `A` beside a constant is an ordinary variable; a lone sign or digit such as `𝟘` more likely means the constant)
            if name.chars().nth(1).is_none() && name.starts_with(char::is_alphabetic) {
                return None;
            }
            let name = shown(&name);
            let why = format!("`{name}` is not a `pattern abbrev`, so it is not matched");
            return Some((why, hides));
        }
        if here.iter().any(|&t| self.text(t) == name) {
            let why = "To match the `pattern abbrev` of that name, declare it above this";
            return Some((why.to_string(), None));
        }
        let has_it = |table: &&Arc<ModuleExports>| self.marked_row(table, name).is_some();
        if let Some(table) = self.marked.iter().find(has_it) {
            let of = self.as_a_warning_says(&table.module);
            let of = crate::names::written(&of);
            let why =
                format!("To match the `pattern abbrev` of `{of}`, bring it in by a `use` line");
            return Some((why, None));
        }
        let own =
            (here.iter().map(|&t| self.text(t))).filter_map(|own| match self.lookup_blocks(own) {
                Some(Visible::Global(g)) => Some((own, g)),
                _ => None,
            });
        let brought = (self.frames.lines().flat_map(|it| &it.marked)).map(|it| (&*it.0, it.1));
        name.chars().nth(3)?;
        let (_, near, g) = crate::nearest::nearest(name, own.chain(brought).take(256))?;
        // (the look makes its row a read of the module's file)
        self.globals.looks().is_a_pattern(g).then_some(())?;
        let near = shown(&near);
        Some((format!("To match `{near}`, write `{near}`"), Some(g)))
    }

    /// The definition marked `pattern` that `table` has under `name`.
    fn marked_row(&self, table: &ModuleExports, name: &str) -> Option<GlobalId> {
        #[expect(
            clippy::disallowed_methods,
            reason = "the ids come from rows that `named_for_a_warning` has just written down"
        )]
        let said = self.globals.looks().as_its_table_says();
        let rows = self.asked.named_for_a_warning(table, name);
        (rows.iter().map(|row| row.global)).find(|g| said.is_a_pattern(*g))
    }

    /// The names that can begin a module's path where the group ends, with their tables: `Prim`, those that `use` lines bring, and the children whose tables are loaded.
    fn modules_by_name(&self) -> Vec<(Unmarked<'_>, &Arc<ModuleExports>)> {
        let own = self.module_name.as_deref().unwrap_or_default();
        let children = (self.declared_children()).chain(self.given_children.iter().cloned());
        let at_hand = move |child: Unmarked<'_>| self.held(&format!("{own}.{child}"))?.ok();
        let children = children.filter_map(move |child| Some((child.clone(), at_hand(child)?)));
        let hidden = |name: &str| {
            self.lookup_local(name).is_some()
                || self.lookup_blocks(name).is_some()
                || self.is_lent_alone(name)
        };
        let brought = self.frames.qualifiers().into_iter();
        (brought.map(|it| (Unmarked::of(it.0), it.1)).chain(children))
            .filter(|it| !hidden(it.0.characters()))
            .collect()
    }

    /// The warnings at the variables of [`Self::if_unused`] join what the group is told. A variable may get several, best first: the session tells the first that [`PatternRead::of_a_constant`] lets through.
    fn note_the_unused(&mut self) {
        let Some(from) = self.if_unused.first().map(|it| it.3) else {
            return;
        };
        // (a tactic, or what fills a hole, may use a variable that was read before it without naming it)
        let may_use = |r: &Resolution| matches!(r.kind, ResKind::Tactic | ResKind::Hole);
        let last = self.resolutions[from..].iter().rposition(may_use);
        let uses = (self.resolutions[from..].iter()).filter(|r| r.occurrence != r.site.span);
        let used: Set<Site> = uses.map(|r| r.site).collect();
        let mut unused = std::mem::take(&mut self.if_unused);
        // (a clause that gives `𝟘` back most likely means the constant)
        let a_sign = |name: &str| !name.contains(|c: char| c.is_alphabetic() || "_◌".contains(c));
        unused.retain(|it| {
            it.2.is_some() && a_sign(&it.0)
                || last.is_none_or(|last| from + last < it.3) && !used.contains(&self.site(it.1))
        });
        if unused.is_empty() {
            return;
        }
        let (modules, mut read) = (self.modules_by_name(), Vec::new());
        for (name, at, hides, _) in unused {
            let behind = |(module, table): &(Unmarked<'_>, &Arc<ModuleExports>)| {
                let g = self.marked_row(table, &name)?;
                // (recorded, so that a cached file is checked again when `g` gains or loses an explicit argument)
                self.globals.looks().get(g);
                let path = format!("{module}.{name}");
                let path = crate::names::shown(&path);
                let why = format!("To match the `pattern abbrev` of that name, write `{path}`");
                Some((why, Some(g)))
            };
            let meant = self.may_have_been_meant(&name, hides);
            let settled = hides.is_some() || matches!(meant, Some((_, None)));
            let modules = if settled { &[] } else { &modules[..] };
            for (why, of_a_constant) in modules.iter().filter_map(behind).chain(meant) {
                read.push(PatternRead {
                    at,
                    said: crate::report::like_a_definition_note(&crate::names::shown(&name), &why),
                    there_only: false,
                    always: true,
                    of_a_constant,
                    constructor: None,
                });
            }
        }
        self.patterns_read.append(&mut read);
    }

    /// Runs `work`, which makes a note that is told only if the group is refused. The group may well be admitted, so nothing that `work` asks, looks at or uses is written down: `x.f` under
    /// a variable `x` depends on nothing else of that spelling.
    pub(super) fn leaving_no_mark<R>(&mut self, work: impl FnOnce(&Self) -> R) -> R {
        let marks = std::mem::take(&mut self.globals.marks);
        let (used, outside) = (self.uses.items.take(), self.asked_outside.take());
        let written = self.uses.spellings.take();
        let made = (self.asked).for_what_only_a_refusal_tells(|| work(self));
        self.globals.marks = marks;
        self.uses.items.replace(used);
        self.uses.spellings.replace(written);
        self.asked_outside.replace(outside);
        made
    }

    /// Hands over what this scope checker has noted and given to no session ([`Admit::patterns_read`]).
    /// [`crate::session::entry::Entry::term`] calls it: a term is no group, so the notes are kept with the group that the term was read into.
    pub(crate) fn take_patterns_read(&mut self) -> Vec<PatternRead> {
        self.note_the_unused();
        std::mem::take(&mut self.patterns_read)
    }

    /// Token `t` is `?` and then digits alone, and was read as a blank: noted ([`Admit::patterns_read`]), once in a group,
    /// whether or not the group is refused. Whoever meant a hole would otherwise not hear of it, and an admitted text would show no
    /// trace of it.
