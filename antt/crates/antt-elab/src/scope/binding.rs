




























                        _ => Self::name_spelling(n),
                        crate::matter::scope::BindsTogether::Record => Self::label_spelling(n),
                    always: true,
                    at,
                    constructor: None,
                    in_one: in_one.clone(),
                    it_is: it_is.clone(),
                    name: match in_one {
                    name: s.named_at(tok),
                    name: s.named_at(tok),
                    name: s.named_at(tok),
                    of_a_constant,
                    return;
                    said: crate::report::like_a_definition_note(&crate::names::shown(&name), &why),
                    self.check_not_module_param(t, they_are)?;
                    there_only: false,
                    },
                "`{name}` here is a constructor of {}, so this pattern matches it and binds no variable. To bind a variable, use another name",
                && !seen.insert(n.as_str())
                && self.globals.file_of(g) != crate::session::PRIM_FILE)
                (is, d) = (is || matches!(mark, cst::Mark::Pattern), *inner);
                .map_err(|twice| self.unless_a_sign_was_bound(twice, l.site));
                .then_some(Some(g)),
                // (recorded, so that a cached file is checked again when `g` gains or loses an explicit argument)
                _ => None,
                _ => None,
                _ => None,
                always,
                always: true,
                at,
                at: self.span(t),
                constructor: None,
                constructor: None,
                crate::matter::scope::Finding::LevelParameterBoundAgain {
                crate::matter::scope::Finding::NamedLikeAParameterOfAnEnclosingBlock {
                crate::matter::scope::Finding::NamePartCannotBeBound {
                cst::Decl::Sig { name, .. } if is => Some(*name),
                for &t in &tb.names {
                format!("To match the `pattern abbrev` of `{of}`, bring it in by a `use` line");
                GlobalKind::Bundle => "the bundle",
                GlobalKind::Con { sort } => Some(unmarked.get(sort).name.as_str()),
                GlobalKind::Def | GlobalKind::Lifted => "the definition",
                GlobalKind::Record => "the record type",
                GlobalKind::Set => "the ruleset",
                GlobalKind::Sort => "the data type",
                GlobalKind::Tactic(..) | GlobalKind::Con { .. } | GlobalKind::Field { .. } => {
                kind,
                let g = self.marked_row(table, &name)?;
                let path = crate::names::shown(&path);
                let path = format!("{module}.{name}");
                let said = format!("the pattern `{name}` binds a new variable; {way}");
                let way = crate::habits::way(name).expect("the table has it");
                let why = format!("To match the `pattern abbrev` of that name, write `{path}`");
                module_param,
                name = crate::names::shown(name)
                name,
                of_a_constant: None,
                of_a_constant: None,
                op_fixity: module_param,
                read.push(PatternRead {
                return (self.finds_cold(l.site, |_| crate::matter::scope::Finding::BoundTwice {
                return None;
                return self.note(at, said, false);
                said,
                said: format!("`{}` {A_PRINTED_BLANK}", self.text(t)),
                self.globals.looks().get(g);
                site,
                Some((why, Some(g)))
                Some(Visible::Global(g)) => Some((own, g)),
                there_only: false,
                there_only: false,
                types.join(" and of "),
                var,
                || last.is_none_or(|last| from + last < it.3) && !used.contains(&self.site(it.1))
                || self.is_lent_alone(name)
                || self.lookup_blocks(name).is_some()
                }
                }
                }
                }
                }
                }))
                });
            "the pattern `{name}` binds a new variable, hiding {what} `{name}`: only a constructor can be matched"
            &mut self.ops,
            (here.iter().map(|&t| self.text(t))).filter_map(|own| match self.lookup_blocks(own) {
            (self.if_unused).push((name.to_string(), at, hides, self.resolutions.len()));
            ),
            .any(PatternRead::is_of_a_printed_blank)
            .binary_search_by(|s| s.as_str().cmp(name))
            .collect()
            .collect();
            .filter(|it| !hidden(it.0.characters()))
            .filter_map(|c| match unmarked.get(*c).kind {
            .get_or_init(|| self.whole.file.iter().filter_map(|&d| marked(d)).collect())
            .is_ok()
            .iter()
            .map(|name| format!("`{}`", crate::names::shown(&name)))
            .patterns_read
            // (`f n rewrite e = t`, `f (x :: xs) = t`)
            // (`n` or `A` beside a constant is an ordinary variable; a lone sign or digit such as `𝟘` more likely means the constant)
            _ => None,
            always: false,
            at,
            clippy::disallowed_methods,
            clippy::disallowed_methods,
            clippy::disallowed_methods,
            constructor: Some(Self::name_spelling(name)),
            debug_assert!(x == self.var_of(tok), "var_of remakes what bind makes");
            debug_assert!(x == self.var_of(tok), "var_of remakes what bind makes");
            for (why, of_a_constant) in modules.iter().filter_map(behind).chain(meant) {
            if let cst::Binder::Typed(tb) | cst::Binder::Implicit(tb) = b {
            if let Some(n) = &l.name
            if name.chars().nth(1).is_none() && name.starts_with(char::is_alphabetic) {
            it.2.is_some() && a_sign(&it.0)
            let behind = |(module, table): &(Unmarked<'_>, &Arc<ModuleExports>)| {
            let meant = self.may_have_been_meant(&name, hides);
            let modules = if settled { &[] } else { &modules[..] };
            let mut is = false;
            let name = self.text(tok);
            let name = shown(&name);
            let of = crate::names::written(&of);
            let of = self.as_a_warning_says(&table.module);
            let s = self.site(self.span(tok));
            let settled = hides.is_some() || matches!(meant, Some((_, None)));
            let why =
            let why = "To match the `pattern abbrev` of that name, declare it above this";
            let why = format!("`{name}` is not a `pattern abbrev`, so it is not matched");
            let x = self.push_local(None, tok, self.span(tok), kind, module_param);
            let x = self.push_local(Some(name), tok, self.span(tok), kind, module_param);
            Local {
            match self.whole.decl(d) {
            None => Some(None),
            None if matches!(name, "rewrite" | "::") => {
            of_a_constant: None,
            reason = "the ids come from rows that `named_for_a_warning` has just written down"
            reason = "the sentence is shown only when the declaration is refused"
            reason = "the sentence is shown only when the declaration is refused"
            return self.finds_cold(self.span(tok), |s| {
            return self.finds_cold(self.span(tok), |s| {
            return self.finds_cold(self.span(tok), |s| {
            return Some((why, hides));
            return Some((why, None));
            return Some((why.to_string(), None));
            return;
            return;
            return;
            return;
            return;
            said: format!(
            self.check_bindable(tok)?;
            self.lookup_local(name).is_some()
            self.note(at, crate::report::a_list_set_tight_note(name), true);
            self.note_binder(n);
            self.patterns_read.push(PatternRead {
            self.patterns_read.push(PatternRead {
            self.rebound.extend([name.to_string()]);
            self.record(self.span(tok), s, ResKind::Local(kind));
            Some(Visible::Cons(_) | Visible::Ambiguous(_)) | None => return,
            Some(Visible::Global(g)) => (self.globals.looks().get(g).kind == GlobalKind::Def
            Some(Visible::Global(g)) => match unmarked.get(g).kind {
            Some(Visible::Opened(_)) => "the opened field",
            Some(Visible::Where(_)) => "the `where` function",
            there_only: true,
            while let cst::Decl::Marked { mark, inner, .. } = self.whole.decl(d) {
            x
            x
            {
            || self.opened_names.contains(name)
            }
            }
            }
            }
            }
            }
            }
            })
            });
            });
            });
            });
            });
            });
            },
            },
            };
        #[expect(
        #[expect(
        #[expect(
        &mut self,
        &mut self,
        &self,
        &self,
        &self,
        &self,
        (brought.map(|it| (Unmarked::of(it.0), it.1)).chain(children))
        (rows.iter().map(|row| row.global)).find(|g| said.is_a_pattern(*g))
        (self.brought)
        (self.marked_here)
        );
        );
        )]
        )]
        )]
        // (a clause that gives `𝟘` back most likely means the constant)
        // (a name part of an operator that stands alone is written in parentheses, `(then)`, and the node has their place)
        // (a tactic, or what fills a hole, may use a variable that was read before it without naming it)
        // (escaped or not: `«then»` and `then` are one atom)
        // (the look makes its row a read of the module's file)
        base: usize,
        binders: &[cst::Binder],
        for (name, at, hides, _) in unused {
        for b in binders {
        for l in &self.locals[base..] {
        hides: Option<GlobalId>,
        if !self
        if !self.patterns_read.iter().any(|p| p.said == said) {
        if (self.locals.iter()).any(|l| l.module_param && l.name.as_deref() == Some(name)) {
        if here.iter().any(|&t| self.text(t) == name) {
        if hides.is_some() {
        if let Some(hides) = hides {
        if let Some(n) = &name {
        if let Some(table) = self.marked.iter().find(has_it) {
        if name.contains('.') {
        if name.starts_with('[') && crate::token::begins_like_a_list(at.text(self.src)) {
        if self.is_brought(name) {
        if self.is_name_tok(tok) {
        if self.is_name_tok(tok) {
        if self.level_index(self.text(tok)).is_some() {
        if self.lookup_local(name).is_some() {
        if self.ops.is_part(name, self.locals.len() as u32) {
        if types.is_empty() {
        if unused.is_empty() {
        in_one: &crate::matter::scope::BindsTogether,
        it_is: &crate::matter::scope::SharesTheTelescope,
        kind: LocalKind,
        kind: LocalKind,
        let (_, near, g) = crate::nearest::nearest(name, own.chain(brought).take(256))?;
        let (label, at) = (self.text(tok), self.span(tok));
        let (modules, mut read) = (self.modules_by_name(), Vec::new());
        let (name, at) = (self.text(tok), self.span(tok));
        let (used, outside) = (self.uses.items.take(), self.asked_outside.take());
        let a_sign = |name: &str| !name.contains(|c: char| c.is_alphabetic() || "_◌".contains(c));
        let at_hand = move |child: Unmarked<'_>| self.held(&format!("{own}.{child}"))?.ok();
        let bare = (written.strip_prefix('(')).and_then(|w| w.strip_suffix(')'));
        let brought = (self.frames.lines().flat_map(|it| &it.marked)).map(|it| (&*it.0, it.1));
        let brought = self.frames.qualifiers().into_iter();
        let children = (self.declared_children()).chain(self.given_children.iter().cloned());
        let children = children.filter_map(move |child| Some((child.clone(), at_hand(child)?)));
        let has_it = |table: &&Arc<ModuleExports>| self.marked_row(table, name).is_some();
        let here = self.marked_here();
        let hidden = |name: &str| {
        let hides = match self.lookup_frames(name) {
        let last = self.resolutions[from..].iter().rposition(may_use);
        let made = (self.asked).for_what_only_a_refusal_tells(|| work(self));
        let marked = |mut d: DeclId| {
        let marks = std::mem::take(&mut self.globals.marks);
        let may_use = |r: &Resolution| matches!(r.kind, ResKind::Tactic | ResKind::Hole);
        let mut seen: TextSet<&str> = TextSet::default();
        let mut types: Vec<String> = (cons.iter())
        let mut unused = std::mem::take(&mut self.if_unused);
        let n = self.locals.len();
        let name = bare.map_or(written, str::trim);
        let name = crate::names::shown(&name);
        let name = name.filter(|n| *n != "_").map(str::to_string);
        let name = self.text(tok);
        let name = self.text(tok);
        let near = shown(&near);
        let own =
        let own = self.module_name.as_deref().unwrap_or_default();
        let r = f(self);
        let rows = self.asked.named_for_a_warning(table, name);
        let said = format!(
        let said = self.globals.looks().as_its_table_says();
        let Some(from) = self.if_unused.first().map(|it| it.3) else {
        let underscore = !self.is_name_tok(tok) || self.text(tok) == "_";
        let unmarked = self.globals.looks().for_words_and_the_editor();
        let unmarked = self.globals.looks().for_words_and_the_editor();
        let used: Set<Site> = uses.map(|r| r.site).collect();
        let uses = (self.resolutions[from..].iter()).filter(|r| r.occurrence != r.site.span);
        let var = crate::build::Var::of_tok(tok, name.is_none(), site);
        let what = match self.lookup_frames(name) {
        let written = at.text(self.src);
        let written = self.uses.spellings.take();
        let x = self.push_local(Some(label), tok, at, LocalKind::Term, false);
        made
        module_param: bool,
        module_param: bool,
        name.chars().nth(3)?;
        name: &str,
        name: Option<&str>,
        Ok(())
        Ok(())
        Ok(())
        Ok(())
        Ok(self.bind_unchecked(tok, kind, module_param))
        Ok(x)
        r
        self.asked_outside.replace(outside);
        self.bind(tok, kind, false)
        self.bind_tok(tok, LocalKind::Term)
        self.bound.names.insert(name.to_string());
        self.check_no_name_part(tok)
        self.check_usable(tok)?;
        self.check_usable(tok)?;
        self.globals.looks().is_a_pattern(g).then_some(())?;
        self.globals.marks = marks;
        self.locals.push(
        self.locals.truncate(n, &mut self.ops);
        self.note(at, said, false);
        self.note_the_unused();
        self.patterns_read.append(&mut read);
        self.patterns_read.push(PatternRead {
        self.record(at, self.site(at), ResKind::Local(LocalKind::Term));
        self.truncate_locals(n);
        self.uses.items.replace(used);
        self.uses.spellings.replace(written);
        site: Span,
        Some((format!("To match `{near}`, write `{near}`"), Some(g)))
        std::mem::take(&mut self.patterns_read)
        they_are: &crate::matter::scope::SharesTheTelescope,
        tok: TokIx,
        tok: TokIx,
        tok: TokIx,
        types.dedup();
        types.sort_unstable();
        unused.retain(|it| {
        use crate::names::shown;
        var
        Var::of_tok(tok, underscore, self.span(tok))
        {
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
        }
        }
        }
        }
        }
        }
        }
        }
        } else {
        });
        });
        };
        };
        };
        };
        };
    #[cold]
    #[inline(never)]
    ) -> crate::build::Var<'t> {
    ) -> Option<(String, Option<GlobalId>)> {
    ) -> SResult<()> {
    ) -> SResult<()> {
    ) -> SResult<()> {
    ) -> SResult<Var<'t>> {
    /// ([`Admit::patterns_read`]) unless it is written behind a qualifier or its data type's name, where nobody means a variable.
    /// ([`Admit::rebinds`]). Also for a binder that a plug-in names (`crate::plugin::Scope::var`, `given_var`), which is no
    /// (Not inlined: its one caller recurs once for each level of a nested pattern.)
    /// [`crate::session::entry::Entry::term`] calls it: a term is no group, so the notes are kept with the group that the term was read into.
    /// [`Self::bind_tok`] of a label of a record type. A label is part of the type and cannot be renamed, so it may be spelled like a name part, which a later field's type
    /// [`Self::bind_tok`] where a pattern may stand, with a warning if the name begins like a list.
    /// [`Self::check_not_module_param`] over a telescope as written.
    /// `at` is a pattern that is a constructor's name with no arguments, and `cons` are the constructors that the name may mean. It is noted
    /// A name about to be bound or declared must be usable: holes and parts alternating, not a
    /// A new local: `tok` is the binder's own token (its name, or its written `_`) and `site` its
    /// A pattern binds the variable `name` at `at`: noted if the spelling means an item here, or is `rewrite` or `::` ([`Admit::patterns_read`]), once for each
    /// a variable `x` depends on nothing else of that spelling.
    /// Bind the name token `tok` (`_` binds anonymously) and record its binding occurrence. Returns
    /// binder into the arena directly drops it.
    /// binders this is called on (an inner block's parameter, a data or record parameter, a record
    /// distinct (the kernel requires it of records).
    /// field) join those parameters in one kernel telescope (spec §4.12), whose names this keeps
    /// Hands over what this scope checker has noted and given to no session ([`Admit::patterns_read`]).
    /// it `hides`; or a marked one that the file declares further down, that a module has from which the header takes such names, or that is in scope under a near spelling.
    /// level parameter here, not a name part of an operator in scope (R1).
    /// local ([`Local::var`]) and returned for the binder's own former; a caller that writes its
    /// local of the scope checker's.
    /// Names bound since `base` must be distinct (one scope: a pattern, a λ's binders, a telescope).
    /// Notes `said` at `at`, once. `always`: [`PatternRead::always`].
    /// place, which is its identity. The variable it is to the surface builder is kept with the
    /// R1 of [`Self::check_bindable`].
    /// Refuse the binder `tok` if an enclosing `module _` block has a parameter of its name: the
    /// Run `f` with the locals it binds popped afterward.
    /// Runs `work`, which makes a note that is told only if the group is refused. The group may well be admitted, so nothing that `work` asks, looks at or uses is written down: `x.f` under
    /// spelling in a group. (Where it means a variable, that is what is hidden, and nothing is said. Nor of a tactic, on which nobody means to match.)
    /// The definition marked `pattern` that `table` has under `name`.
    /// The definition that an unused pattern variable `name` may have been meant to match, in words, and the definition that is to be a constant for that. It is the one that
    /// The names that can begin a module's path where the group ends, with their tables: `Prim`, those that `use` lines bring, and the children whose tables are loaded.
    /// The signatures at the file's top level that are marked `pattern`.
    /// The text of the group in hand binds a variable `name`: noted ([`Admit::binds`]), and noted apart if it hides what the header or an `open` line brings
    /// the variable it is to the surface builder, for the binder's own former.
    /// The variable that [`Self::bind_tok`] made of the binder token `tok`, made again.
    /// The warnings at the variables of [`Self::if_unused`] join what the group is told. A variable may get several, best first: the session tells the first that [`PatternRead::of_a_constant`] lets through.
    /// Token `t` is `?` and then digits alone, and was read as a blank: noted ([`Admit::patterns_read`]), once in a group,
    /// trace of it.
    /// whether or not the group is refused. Whoever meant a hole would otherwise not hear of it, and an admitted text would show no
    /// Whether the header or an `open` line brings the spelling.
    /// writes `(x)`, and like a level parameter, which is read where a level stands and the label nowhere there.
    fn bind_unchecked(&mut self, tok: TokIx, kind: LocalKind, module_param: bool) -> Var<'t> {
    fn marked_row(&self, table: &ModuleExports, name: &str) -> Option<GlobalId> {
    fn modules_by_name(&self) -> Vec<(Unmarked<'_>, &Arc<ModuleExports>)> {
    fn note_the_unused(&mut self) {
    pub(crate) fn note_binder(&mut self, name: &str) {
    pub(crate) fn take_patterns_read(&mut self) -> Vec<PatternRead> {
    pub(super) fn a_printed_blank_is_read(&mut self, t: TokIx) {
    pub(super) fn bind(
    pub(super) fn bind_in_a_pattern(&mut self, tok: TokIx) -> SResult<Var<'t>> {
    pub(super) fn bind_label(&mut self, tok: TokIx) -> SResult<Var<'t>> {
    pub(super) fn bind_tok(&mut self, tok: TokIx, kind: LocalKind) -> SResult<Var<'t>> {
    pub(super) fn check_bindable(&mut self, tok: TokIx) -> SResult<()> {
    pub(super) fn check_distinct(
    pub(super) fn check_no_name_part(&mut self, tok: TokIx) -> SResult<()> {
    pub(super) fn check_not_module_param(
    pub(super) fn check_params_not_module_params(
    pub(super) fn is_brought(&self, name: &str) -> bool {
    pub(super) fn leaving_no_mark<R>(&mut self, work: impl FnOnce(&Self) -> R) -> R {
    pub(super) fn marked_here(&self) -> &[TokIx] {
    pub(super) fn may_have_been_meant(
    pub(super) fn note(&mut self, at: Span, said: String, always: bool) {
    pub(super) fn note_a_constructor_pattern(&mut self, at: Span, cons: &[GlobalId]) {
    pub(super) fn note_what_a_pattern_hides(&mut self, name: &str, at: Span) {
    pub(super) fn push_local(
    pub(super) fn scoped<T>(&mut self, f: impl FnOnce(&mut Self) -> SResult<T>) -> SResult<T> {
    pub(super) fn truncate_locals(&mut self, n: usize) {
    pub(super) fn var_of(&self, tok: TokIx) -> Var<'t> {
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
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Binding a local name, and what is noted of binders and of what they hide.
impl<'a, 't> Scoper<'a, 't> {
use super::*;
}
