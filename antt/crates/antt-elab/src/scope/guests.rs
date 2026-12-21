// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Imported syntax (`crate::plugin`), and antt as the guest of another front end's text (`crate::session::entry`).

use super::*;

impl<'a, 't> Scoper<'a, 't> {
    /// A `using` item marked `syntax`: the module must export it as that. (Every import stands above
    /// the first declaration, which is where the lexer looks for marked items: so it
    /// has read the text below with this pair in force.)
    pub(super) fn import_syntax(
        &mut self,
        i: &ImportWords<'_>,
        it: &ImportItem<'_>,
        exports: &Arc<ModuleExports>,
    ) -> SResult<()> {
        use crate::matter::scope::Finding;
        let name = it.name.text;
        // (what a plug-in says of its module is held whole)
        let exports = &Arc::clone(exports);
        // (what a finding here holds of the line; `rows`: the rows for items that answer to the name)
        let leaf = |s: &Self, rows: &[&Import]| {
            // (where a row for an item answers to it, it is an ordinary name)
            let asked = match rows {
                [] => Self::name_of_syntax(name),
                rows => s.named_by(name, rows),
            };
            s.leaf_read(i, it, exports, exports, asked)
        };
        if !self
            .asked
            .all_of(exports)
            .syntax()
            .iter()
            .any(|s| s == name)
        {
            let rows = self.asked.named(exports, name);
            let leaf = leaf(self, &rows);
            let finding = match (rows.is_empty(), self.asked.all_of(exports).syntax()) {
                (false, _) => Finding::NameAsSyntax { leaf },
                (true, []) => Finding::NoSyntax { leaf },
                (true, all) => Finding::NoSuchSyntax {
                    leaf,
                    has: (all.iter()).map(|s| Self::name_of_syntax(s)).collect(),
                },
            };
            return self.finds(it.name.at, finding);
        }
        // (of a written line the lexer has asked this already)
        let local = it.local();
        let Some(shape) = crate::plugin::shape(local.text) else {
            return self.finds(
                local.at,
                Finding::CannotNameSyntax {
                    leaf: leaf(self, &[]),
                    local: Self::name_of_syntax(local.text),
                },
            );
        };
        // (what the uses are known by: the word if there is one, which no two imports of a text share, and else the opener)
        let known_by = shape.word.unwrap_or(shape.open);
        (self.syntax).push((
            known_by.to_string(),
            Arc::clone(exports),
            name.to_string(),
            local.text.to_string(),
            local.at,
        ));
        Ok(())
    }

    pub(super) fn syntax_is_no_term(&self, export: &str, module: &str) -> String {
        format!(
            "`{export}` is syntax that module `{module}` exports, not a term: it cannot be named by itself, passed or applied in part; write it around a body, and to pass it as a function write a λ whose body uses it",
            module = crate::names::written(&self.mounts.written(module))
        )
    }

    /// One use of imported syntax: the node that the exporting module's plug-in builds for it.
    /// Never inlined, as [`Self::item_qname`] is not.
    #[inline(never)]
    pub(super) fn syntax_use(&mut self, open: TokIx, body: TokIx, whole: Span) -> SResult<Node> {
        self.uses_met += 1;
        self.probe(whole)?;
        let opener = self.text(open);
        // (an opener with a word: `quote {`, the spaces as they are written)
        let known_by = opener.split(' ').next().unwrap_or(opener);
        let known_by = known_by
            .strip_suffix(['(', '{'])
            .filter(|w| !w.is_empty())
            .unwrap_or(known_by);
        let Some((_, exports, export, ..)) = self.syntax.iter().find(|(o, ..)| o == known_by)
        else {
            // (the lexer took the pair from a header line, and a line that is refused stops the file)
            return self.internal(whole, format_args!("`{opener}` was read as the opener of imported syntax, and no import brought it in"));
        };
        let (exports, export) = (Arc::clone(exports), export.clone());
        if self.pattern_mode {
            return self.finds_cold(whole, |_| crate::matter::scope::Finding::SyntaxInAPattern {
                syntax: Self::as_it_is_kept(&export),
            });
        }
        if self.text(body) == "◌" {
            return self.err(whole, self.syntax_is_no_term(&export, &exports.module));
        }
        let Some(plugin) = self.plugins.of_module(&exports.module).cloned() else {
            return self.internal(
                whole,
                format_args!(
                    "module `{}` exports syntax and the session has no plug-in for it",
                    crate::names::written(&exports.module)
                ),
            );
        };
        let file = self.module_name.clone();
        let body = self.span(body);
        let at = crate::plugin::Bracket {
            module: &exports.module,
            export: &export,
            file: file.as_deref(),
            src: self.src,
            written: self.src,
            whole,
            body,
        };
        let by = std::sync::Arc::new(crate::ast::ByPlugin {
            at: whole,
            export: export.clone(),
            module: exports.module.clone(),
            plugin: plugin.describe(),
        });
        // (a host's group may come with a misuse of the host's own, which stays where it is)
        let group = self.group_mut();
        let (clean, from) = (!group.is_misused(), group.nodes());
        // (it places what is made from here on, and nothing older)
        let floor = group.raise_floor(from);
        // (it is lent the group by `&mut`, and could leave another in its place)
        let lent = group.own().clone();
        let around = self.uses_at_work;
        self.uses_at_work = around + 1;
        let built = plugin.build(
            &at,
            &mut crate::plugin::Scope::new(
                self,
                Arc::clone(&exports),
                by.plugin.as_str().into(),
                whole,
                lent.clone(),
            ),
        );
        // (set, not counted down: a use within this one that a panic left has not counted itself off, if
        // the plug-in caught the panic)
        self.uses_at_work = around;
        if around == 0 {
            self.asked.after_a_refusal.set(false);
        }
        // what the plug-in got wrong is said as its fault, at the use, and not as antt's: here what
        // can be seen here, and the rest when the group is checked (`session/entry.rs`
        // `check_group`), which is told whose the nodes are
        let blame = |what: String| ScopeError {
            span: whole,
            message: by.blamed(what).into(),
            kind: ScopeErrorKind::Scope,
        };
        let swapped = *self.group_mut().own() != lent;
        let fault = if swapped {
            // (what antt has made so far means nothing in that group, and antt does not go on in it)
            self.group_mut().left_by_a_plugin(&by.plugin, whole);
            Some(blame(
                "left another group in the place of the one that antt lent it".into(),
            ))
        } else {
            self.group_mut().raise_floor(floor);
            self.group_mut()
                .made(from, crate::ast::Maker::Plugin(std::sync::Arc::clone(&by)));
            let misuse = self.group_mut().misuse().filter(|_| clean);
            misuse.map(|m| match m.kind {
                // (the one misuse that the text's author may have caused)
                crate::build::MisuseKind::TooDeep {
                    limit,
                    of: crate::build::Nested::Terms,
                } => ScopeError {
                    span: whole,
                    message: format!(
                        "deep nesting: the term that the plug-in ({}) gives for this use of `{}` nests deeper than {limit} levels, more than the checker's stack can follow (a limit of this build of the checker, not a judgment about the input: the same syntax written for a smaller term passes)",
                        by.plugin, by.export
                    )
                    .into(),
                    kind: ScopeErrorKind::ResourceLimit,
                },
                _ => blame(format!("misused the surface builder ({m})")),
            })
        };
        let sticks = self.sticks.take();
        // The report that is kept is the first one found. Every use around that one is refused with the
        // same report, whatever its plug-in made of the refusal that `Scope::term` handed it. A misuse
        // stays on the group until the outermost of them has returned, so none of them builds anything
        // more: the nodes made since the misuse are placeholders, and in a group without a misuse a
        // plug-in that had kept such a placeholder could place it.
        if let Some(fault) = self.use_at_fault.take().or(fault) {
            self.a_plugin_was_at_fault = true;
            if around > 0 {
                self.use_at_fault = Some(fault.clone());
            } else if clean && !swapped {
                // (a misuse on a group that was clean when the plug-in was called is a plug-in's)
                self.group_mut().take_misuse();
            }
            return Err(fault);
        }
        if let Some(refusal) = sticks {
            return Err(refusal);
        }
        match built {
            Ok(n) if self.group_mut().made_since(&n, from) => Ok(n),
            Ok(_) => Err(blame(
                "returned a node of another group, or one that it did not make for this use".into(),
            )),
            // (a body sees nothing of the text around it, so neither is anything wrong there)
            Err(r) if !(r.at.holds_in(self.src) && whole.covers(r.at)) => Err(blame(format!(
                "refused this at bytes {}..{}, which lie outside this use of its syntax, saying \"{}\"",
                r.at.start, r.at.end, r.message
            ))),
            Err(r) => Err(ScopeError {
                span: r.at,
                message: r.message,
                kind: r.kind,
            }),
        }
    }

    /// [`crate::plugin::Scope::group`].
    pub(crate) fn syntax_group(&mut self) -> &mut crate::build::Group<'t> {
        self.group_mut()
    }

    /// [`crate::plugin::Scope::local`].
    pub(crate) fn syntax_local(
        &mut self,
        name: &str,
        at: Span,
    ) -> Result<Option<Node>, crate::plugin::Refusal> {
        if !at.holds_in(self.src) {
            return Err(crate::plugin::Refusal::no_place(at));
        }
        let Some((_, local)) = self.lookup_local(name) else {
            return Ok(None);
        };
        let (var, site, kind) = (local.var, self.site(local.site), local.kind);
        self.record(at, site, ResKind::Local(kind));
        let from = self.group_mut().nodes();
        let n = self.group_mut().local(var, at);
        self.group_mut().made(from, crate::ast::Maker::Antt(at));
        Ok(Some(n))
    }

    /// [`crate::plugin::Scope::term`]: the stretch is lexed and parsed now, its tokens numbered on
    /// from the text's and its tree kept beside the text's, and scoped where the scope checker stands.
    /// `refused`: why antt reads nothing for the plug-in there, if it does not.
    pub(crate) fn syntax_term(
        &mut self,
        at: Span,
        refused: Option<Box<crate::message::Message>>,
    ) -> Result<Node, crate::plugin::Refusal> {
        let read = match refused {
            Some(why) => Err(crate::plugin::Refusal::new(at, *why)),
            None => self.read_a_plugins_term(at),
        };
        if let Err(refusal) = &read {
            self.a_plugin_was_refused(Some(refusal));
        }
        read
    }

    /// A call of [`crate::plugin::Scope`] has refused the plug-in something: a term, the end of a stretch of antt's text, a name. The plug-in may drop the
    /// refusal and go on, and nobody knows what it then leaves unasked. So something of the text counts as unread, and no leaf of its `use` lines
    /// is called unused. A refusal that says nothing of the text is not the plug-in's to drop ([`crate::plugin::Refusal::sticks`]). At a limit the check may have more
    /// stack left than this reading had, and so read further, so the reading counts as cut short ([`Scoper::met_a_limit`]), in a probe's contents too.
    pub(crate) fn a_plugin_was_refused(&mut self, refusal: Option<&crate::plugin::Refusal>) {
        if let Some(refusal) = refusal.filter(|it| it.sticks()) {
            self.at_a_limit |= refusal.kind == ScopeErrorKind::ResourceLimit;
            self.sticks.get_or_insert_with(|| refusal.clone().into());
        }
        self.uses.unread.set(true);
    }

    fn read_a_plugins_term(&mut self, at: Span) -> Result<Node, crate::plugin::Refusal> {
        if !at.holds_in(self.src) {
            return Err(crate::plugin::Refusal::no_place(at));
        }
        let guests = crate::token::Guests::new(&self.plugins, self.stack);
        let toks =
            crate::token::lex_stretch(self.src, at, &self.toks.syntax, self.lines(), guests)?;
        let toks = crate::layout::layout_term(self.src, toks)?;
        let (tree, e) = crate::parse::parse_term(self.src, &toks, self.toks.end(), self.stack)?;
        self.toks.grow(toks);
        let outer = std::mem::replace(&mut self.cst, self.whole.adopt(tree));
        // (they name expressions of the tree that stepped aside)
        let signatures = std::mem::take(&mut self.signatures);
        let from = self.group_mut().nodes();
        let gone_on_past = self.refusals_passed.len();
        // (A plug-in may make something else of a term that is refused, so here a refusal stays one, as it is outside a probe.)
        let passes = std::mem::take(&mut self.passes_unknown_members);
        let n = self.scoped(|s| s.term(e));
        self.passes_unknown_members = passes;
        self.group_mut().made(from, crate::ast::Maker::Antt(at));
        self.signatures = signatures;
        self.cst = outer;
        // (A reading that goes on has read the term to its end. The plug-in is told what the check that elaborates would tell it, since
        // it may make something else of a term that is refused: read another stretch, say.)
        // (What it is told of counts no more: a plug-in around this one hears only of what this one passes on.)
        if let Some(first) = self.refusals_passed.drain(gone_on_past..).next() {
            self.asked.after_a_refusal.set(true);
            // (the plug-in hears of the first refusal, and not of a limit at which the term then ended)
            self.at_a_limit |= matches!(&n, Err(e) if e.kind == ScopeErrorKind::ResourceLimit);
            return Err(first.into());
        }
        Ok(n?)
    }

    /// [`crate::plugin::Scope::antt`]; `within` is the use in hand.
    pub(crate) fn syntax_antt(
        &self,
        from: usize,
        until: &str,
        within: Span,
    ) -> Result<usize, crate::plugin::Refusal> {
        if !Span::at(from).holds_in(self.src) {
            return Err(crate::plugin::Refusal::no_place(Span::at(from)));
        }
        let guests = crate::token::Guests::new(&self.plugins, self.stack);
        let src = &self.src[..within.end as usize];
        Ok(crate::token::antt_end(
            src,
            from,
            until,
            &self.toks.syntax,
            guests,
        )?)
    }

    /// [`crate::plugin::Scope::name`].
    pub(crate) fn syntax_name(
        &mut self,
        name: &crate::names::Name,
        at: Span,
    ) -> Result<crate::names::NameRef<'t>, crate::names::NameRefused> {
        crate::names::stands_at(self.src, name, at)?;
        let tok = TokIx(self.toks.end());
        (self.toks).grow(crate::token::one_name_spelling(
            self.src,
            at,
            self.lines(),
            std::borrow::Cow::Borrowed(name.canonical()),
        ));
        Ok(crate::names::NameRef::of_name_tok(tok))
    }

    /// [`crate::plugin::Scope::generated`] and, with `given`, [`crate::plugin::Scope::given`]: a name
    /// that stands in no text, as [`crate::names::NameTable`] makes them. The
    /// scope checker holds the text's tokens shared and has no table, so the name is one more
    /// piece that the tokens grow by.
    /// `text` is the name's canonical spelling.
    pub(crate) fn syntax_unwritten(
        &mut self,
        text: &str,
        by: &std::sync::Arc<str>,
        anchor: Span,
        given: bool,
    ) -> Result<TokIx, crate::names::NameRefused> {
        crate::names::may_generate(self.src, text, anchor)?;
        let tok = TokIx(self.toks.end());
        let lines = self.lines();
        (self.toks).grow(crate::token::one_unwritten(
            self.src, text, by, anchor, given, lines,
        ));
        Ok(tok)
    }

    /// The id of the binder whose name is token `tok`.
    pub(crate) fn syntax_binder_id(&self, tok: TokIx) -> BinderId {
        self.toks.binder_id(tok)
    }

    /// The export set of a module that this text imports, by the name written; the prelude's too.
    /// (Not of all that an import here COULD name: `Prim.Axiom` is importable in every file.) It is handed to a plug-in, which may go
    /// through its rows: so all that it says counts ([`Asked::hands_over`]).
    pub(crate) fn syntax_available(&self, module: &str) -> Option<Arc<ModuleExports>> {
        let found = self.syntax_imported(module)?;
        self.asked.hands_over(found);
        Some(Arc::clone(found))
    }

    /// A plug-in asks for `name`, or for all, in the table of the exporter of the syntax in use or of a module that this imports. Such a table counts whole already. So the question is
    /// written down only where a part lacks rows ([`AskedOfView::in_vain`]).
    pub(crate) fn a_plugin_asks(&self, table: &ModuleExports, name: Option<&str>) {
        #[expect(clippy::disallowed_fields, reason = "it is written down just below")]
        let lacks_rows = table.hidden.lacks_rows();
        match name {
            Some(name) if lacks_rows => _ = self.asked.named(table, name),
            Some(_) => {}
            None => self.asked.may_miss(table),
        }
    }

    /// What such a module ([`Self::syntax_available`]) exports as `name`. The plug-in is handed the ids and no table, so only what the
    /// table says of that spelling counts ([`Asked::named`]).
    pub(crate) fn syntax_named(&self, module: &str, name: &str) -> Vec<GlobalId> {
        let rows = (self.syntax_imported(module)).map(|found| self.asked.named(found, name));
        rows.into_iter().flatten().map(|i| i.global).collect()
    }

    /// The export set of a module that this text imports, by the name written; the prelude's too. Nothing is written down.
    fn syntax_imported(&self, module: &str) -> Option<&Arc<ModuleExports>> {
        let found = self.available.get(module)?.as_ref().ok()?;
        // (By the name and the view, not by the address: a child's row for its parent has a table of its own if the child was made in this check, and the graph's if it was loaded.)
        let is_it = |it: &ModuleExports| (&it.module, it.whole) == (&found.module, found.whole);
        // (In a term that a front end hands over, a leaf that brings an item of the module counts too. A file's plug-in is lent only the modules that its lines bring.)
        let by_an_item =
            || self.mentioned.is_none() && (self.taken_from).any(|_, from| is_it(from));
        let imported = module == crate::session::PRIM_MODULE_NAME
            || self.frames.outward().any(|(at, f)| {
                let holds = |it: &str| self.frames.module_past(it, true).map(|it| it.0) == Some(at);
                (f.lines.qualifiers).any(|name, table| is_it(table) && holds(name))
            })
            || by_an_item();
        // (a use of the line that brought the module, with no name of the text behind it: [`Scoper::unused_leaves`])
        if imported {
            (self.asked.stepped_into.borrow_mut()).insert(found.module.clone());
        }
        imported.then_some(found)
    }

    /// [`crate::plugin::Scope::global`].
    pub(crate) fn syntax_global(&self, g: GlobalId) -> Option<&GlobalEntry> {
        self.globals.looks().whole_row(g)
    }

    /// [`crate::plugin::Scope::handed`].
    pub(crate) fn syntax_handed(&self, key: &str) -> Option<Var<'t>> {
        let found = self.handed.iter().rev().find(|(k, _)| k == key);
        found.map(|(_, var)| *var)
    }

    // ---- antt as the guest of another front end's text (crate::session::entry::Entry::term)

    /// A leaf of a `use` tree that a host's text holds, which comes with a term or is stated with the module: it is read as a leaf of a file's `use` line is
    /// ([`Self::words_of_a_leaf`], [`Self::import_line`]). Its first name is a library's. A glob is refused: it must name a module below the file's own, and
    /// this leaf stands in no file. `at`: where a leaf that no text wrote is reported.
    pub(crate) fn guest_use(
        &mut self,
        u: &crate::session::entry::GuestUse,
        at: Span,
    ) -> SResult<()> {
        use crate::session::entry::GuestBrings;
        let (whole, last) = (u.whole(), u.places.last().copied().unwrap_or(at));
