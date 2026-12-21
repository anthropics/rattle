// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a dotted name refers to, and the refusal of one that refers to nothing.

use super::*;

impl<'a, 't> Scoper<'a, 't> {
    /// The refusal of the dotted `name` where the nearest binding of its first name has no members, and so hides what stands further out:
    /// what that binding is, and how what it hides is written.
    /// `None` where the nearest binding has members, is a module or is ambiguous, where there is none, and for a path behind `package.`.
    pub(super) fn under_a_nearer_name(&self, name: Dotted<'_>) -> Option<crate::message::Message> {
        let nearer = self.nearest_has_no_members(name)?;
        let text = name.names;
        let (first, _) = text.split_once('.')?;
        let (shown, first) = (crate::names::shown(&text), crate::names::shown(&first));
        let mut why = crate::message::Message::from(format!(
            "`{shown}`: `{first}` is {nearer} here, and has no members"
        ));
        if let Some(written) = self.written_past_what_hides_it(text) {
            why.advise(format!("what `{first}` hides {written}"));
        }
        Some(why)
    }

    /// [`Self::not_had`], and how the field is written if a `*` brings one under the first name. If the loader was not asked for the module, that is said instead.
    #[cold]
    #[inline(never)]
    fn not_had_for_a_term(
        &self,
        module: &str,
        rest: &str,
        name: Dotted<'_>,
    ) -> crate::message::Message {
        let a_field = |it: &(_, _)| !name.rooted && self.came_by_a_star(it.0);
        let field = name.names.split_once('.').filter(a_field);
        let held = self.held(module);
        if held.is_none() && field.is_some_and(|it| Unmarked::of(it.0).characters() == module) {
            let module = crate::names::written(&self.mounts.written(module)).to_string();
            return format!(
                "`{name}`: the module `{module}` was not loaded, because this file stops further down"
            )
            .into();
        }
        let (mut why, told) = (
            self.not_had(module, rest, name),
            matches!(held, Some(Err(_))),
        );
        if let Some((first, rest)) = field.filter(|_| told && !self.pattern_mode) {
            let [first, rest] = [first, rest].map(|it| crate::names::shown(&it).to_string());
            why.advise_perhaps(format!("for the field, write `({first}).{rest}`"));
        }
        why
    }

    /// The dotted name `text` at `span` of a term, where the nearest binding of its first name has no members; `nearer` says in words what that
    /// binding is ([`Self::nearest_has_no_members`]). It is the projections from it, `r.f.g` as `((r).f).g`. The first name
    /// is read as it is by itself. Each label is a token made over its own place in the text.
    ///
    /// Where the name would be a path if the binding were not there, that is noted, with how the path is written: told if the group is
    /// refused, since whoever wrote `prog.Mem.P` under a variable `prog` may have meant the library.
    pub(super) fn projections(&mut self, text: &str, span: Span, nearer: &str) -> SResult<Node> {
        let mut segments = crate::token::segments(self.src, span);
        let first = segments.next().expect("a name has a segment");
        self.refuse_for_the_host(Dotted::plain(text), span)?;
        if let Some(lent) = self.lent_as(text).filter(|it| it.read > 1) {
            let (means, reached, fields) = (lent.means, lent.reached, lent.fields.to_vec());
            let read = segments.by_ref().take(lent.read - 1).map(|it| it.span);
            let read: Vec<Span> = std::iter::once(first.span).chain(read).collect();
            let [at, whole] = [reached, read.len()].map(|names| first.span.join(read[names - 1]));
            let mut head = match means {
                Lent::Global(g) => {
                    let (to, kind) = (self.globals.for_the_editor(g), self.global_res_kind(g));
                    self.record(at, to, kind);
                    self.refuse_a_bundle(g, at)?;
                    match self.globals.get(g).kind {
                        GlobalKind::Con { .. } => {
                            (self.group_mut()).constructor_written(vec![g], true, at)
                        }
                        _ => self.group_mut().global(g, at),
                    }
                }
                Lent::Local(var) => self.group_mut().local(var, at),
                Lent::Refused(_) => unreachable!("refused above"),
            };
            for field in fields {
                let field = crate::names::NameRef::of_name_tok(self.guest_token(&field, whole)?);
                head = self.group_mut().proj(head, field, whole);
            }
            return Ok(self.projected(head, segments, span));
        }
        let Some(Named::Term(head)) =
            self.named_spelled(&first.text, first.span, first.span, usize::MAX)?
        else {
            let first = crate::names::shown(&first.text);
            let mut why = crate::message::Message::from(format!(
                "`{}`: `{first}` is {nearer} here, and has no members",
                crate::names::shown(&text),
            ));
            if let Some(written) = self.written_past_what_hides_it(text) {
                why.advise(format!("what `{first}` hides {written}"));
            }
            return self.err(span, why);
        };
        let hidden = self.leaving_no_mark(|s| s.written_past_what_hides_it(text));
        let shown = crate::names::shown(&first.text);
        // (or the line that brought the first name went past a module of its spelling, which has the next)
        let beside = || {
            let next = text
                .split('.')
                .nth(1)
                .filter(|_| self.mentioned.is_some())?;
            let name = &*first.text;
            if self.lookup_local(name).is_some() || self.lookup_blocks(name).is_some() {
                return None;
            }
            let a_row = (self.passed_by.iter()).find(|(it, module, _)| {
                it == name
                    && (self.asked)
                        .for_what_only_a_refusal_tells(|| self.asked.has_a_row(module, next))
            });
            let a_child = || self.children_passed_by.iter().find(|(it, _)| it == name);
            let path = (a_row.map(|(_, _, path)| path)).or_else(|| Some(&a_child()?.1))?;
            let line = self.on_a_line(path);
            Some(format!("For the module `{shown}`, add `use {line}`"))
        };
        let further = hidden.map(|path| format!("What `{shown}` hides {path}"));
        let further = further.or_else(beside);
        let of_an_item = further.is_none() && self.lookup_local(&first.text).is_none();
        let further = further.or_else(|| self.noted_with_a_dash(text, of_an_item.then_some(1)?));
        if let Some(further) = further {
            let said = format!(
                "`{}` is read as a projection from `{shown}`, which is {nearer} here. {further}",
                crate::names::shown(&text),
            );
            if !self.patterns_read.iter().any(|p| p.said == said) {
                self.patterns_read.push(PatternRead {
                    at: span,
                    said,
                    there_only: false,
                    always: false,
                    of_a_constant: None,
                    constructor: None,
                });
            }
        }
        Ok(self.projected(head, segments, span))
    }

    /// [`Self::with_a_dash`] for a note on a projection, of `text` as far as the name behind its dot number `dot`, counted from one.
    fn noted_with_a_dash(&mut self, text: &str, dot: usize) -> Option<String> {
        let end = text
            .match_indices('.')
            .nth(dot)
            .map_or(text.len(), |it| it.0);
        let advice = self.leaving_no_mark(|s| s.with_a_dash(&text[..end]))?;
        let advice = crate::message::antt_syntax::parts(advice.as_slice());
        Some(advice.replacen("did", "Did", 1))
    }

    /// How far `text` is read by the paths that a host lends ([`Self::guest_path`]): one name, if nothing is lent behind the first. Nothing stands behind a path that ends in a field.
    pub(crate) fn lent_as(&self, text: &str) -> Option<LentAs<'_, 't>> {
        if self.behind.is_empty() {
            return None;
        }
        let names: Vec<&str> = text.split('.').collect();
        let first = names[0];
        let refused = |it: Lent<'t>| matches!(it, Lent::Refused(_));
        let bound = self.lookup_blocks(first).is_some();
        // (the longest path from the name number `from` on that is lent behind `owner`, and where it ends)
        let behind = |owner: Option<Lent<'t>>, from: usize| {
            let lent = |n| {
                let (means, fields) = self.behind.get(&(owner, names[from..n].join(".")))?;
                (owner.is_some() || !bound || refused(*means)).then_some((*means, &fields[..], n))
            };
            (from + 1..=names.len()).rev().find_map(lent)
        };
        let (mut means, mut fields, mut read) = match (self.lookup_local(first), behind(None, 0)) {
            (Some((_, local)), _) => (Lent::Local(local.var), &[][..], 1),
            (None, Some(alone)) => alone,
            (None, None) => match self.lookup_frames(first)? {
                Visible::Global(g) => (Lent::Global(g), &[][..], 1),
                _ => return None,
            },
        };
        let (mut reached, mut a_member) = (read, None);
        while let Some(next) =
            behind(Some(means), read).filter(|_| fields.is_empty() && !refused(means))
        {
            if matches!(means, Lent::Global(g) if self.has_member(g, names[read])) {
                a_member.get_or_insert(read);
            }
            if next.0 != means {
                reached = next.2;
            }
            (means, fields, read) = next;
        }
        Some(LentAs {
            read,
            means,
            fields,
            reached,
            a_member,
        })
    }

    /// Refuses `name` if it begins with a path that is [`Lent::Refused`].
    pub(super) fn refuse_for_the_host(&self, name: Dotted<'_>, span: Span) -> SResult<()> {
        let lent = self.lent_as(name.names).filter(|_| !name.rooted);
        let Some((Lent::Refused(reason), read)) = lent.map(|it| (it.means, it.read)) else {
            return Ok(());
        };
        self.finds_cold(span, |s| {
            let path = Vec::from_iter(name.names.split('.').take(read)).join(".");
            let mut what = Box::new(s.unbound(&path));
            what.name = Self::name_spelling(&path);
            what.why = crate::matter::scope::Unbound::RefusedByTheHost { reason };
            crate::matter::scope::Finding::NotInScope { what }
        })
    }

    /// `of` with the projections `segments`, the rest of the dotted name at `span`.
    fn projected(
        &mut self,
        mut of: crate::build::Node,
        segments: impl Iterator<Item = crate::token::Segment<'a>>,
        span: Span,
    ) -> Node {
        for label in segments {
            let whole = Span::new(span.start as usize, label.span.end as usize);
            let tok = TokIx(self.toks.end());
            // (the token that the lexer makes of `.f` behind a bracket, dot and all, so that `r.f` and `(r).f` are one tree)
            let dotted = Span::new(label.span.start as usize - 1, label.span.end as usize);
            let mut one = crate::token::one_name(self.src, dotted, self.lines());
            let place = match label.kind {
                TokKind::Numeral(k) => Some(k),
                _ => atoms::as_a_place(&label.text),
            };
            one.toks[0].kind = place.map_or(TokKind::ProjName, TokKind::ProjNum);
            self.toks.grow(one);
            of = match place {
                Some(k) => self.group_mut().proj_n_written(of, k, tok, whole),
                // (a reserved word behind a dot is the label that it spells; the lexer refuses a numeral that is too large)
                None => {
                    let field = crate::names::NameRef::of_name_tok(tok);
                    self.group_mut().proj(of, field, whole)
                }
            };
        }
        of
    }

    /// What is found of the dotted `name`, in a term or on a line that wants a thing of one kind, if it is all a module's path: from a library's name, from a child of this module or from a
    /// module's qualifier on, through whatever rows.
    /// That is the tree's word ([`Self::by_the_tree`]): the file need not have that module, nor the module before the last name. So it would be untrue, or no help, to say that no
    /// module is found by what stands before the last name, or that the module there has no such name.
    ///
    /// `None`:
    /// - it is no such path;
    /// - the file may not name a module on the way: why not is told;
    /// - the walk led to no module, and its first name is a variable or a name in scope, as for [`Self::of_a_whole_path`];
    /// - it begins with `Prim` and is not `Prim.Axiom`, `Prim.Derive` or `Prim.Cof`: of those paths more is said ([`Self::of_prim`]).
    ///
    /// `led_to`: where the walk down the name has led, if it has led to a module: that module's whole name, and what is left of the name.
    pub(super) fn a_name_that_is_all_a_modules_path(
        &self,
        name: Dotted<'_>,
        led_to: Option<(&str, &str)>,
    ) -> Option<crate::matter::scope::Finding> {
        use crate::matter::scope::Finding;
        self.mentioned.as_ref()?;
        let names = name.names;
        let (first, rest) = names.split_once('.')?;
        let means_something_else =
            || self.lookup_local(first).is_some() || self.lookup_frames(first).is_some();
        let no_path = !name.rooted && led_to.is_none() && means_something_else();
        let below_prim = first == crate::session::PRIM_MODULE_NAME
            && !["Axiom", "Derive", "Cof"].contains(&rest);
        if below_prim || no_path {
            return None;
        }
        // (Where the walk has led to a module, by whatever names, a qualifier or a row among them, the name stands for what is left of it below that module. Else it begins at a child of
        // this module, or at the roots.)
        let (mut at, left) = match led_to {
            Some((module, left)) => (module.to_string(), Unmarked::of(left).to_string()),
            None => match self.own_child_named(first).filter(|_| !name.rooted) {
                Some(child) => (child, rest.to_string()),
                None => (first.to_string(), rest.to_string()),
            },
        };
        // (that each name is a child which the file may name is the tree's word: nothing is fetched for it)
        for next in left.split('.') {
            match self.by_the_tree(&at, next, true) {
                ByTheTree::AChild => at = format!("{at}.{next}"),
                _ => return None,
            }
        }
        Some(Finding::NameIsAModule {
            written: Self::dotted_name(name),
            module: Box::new(self.module_by_its_name(&at)),
        })
    }

    /// The refusal of `name`, which is written behind `package` and is read as no path here: why not. Where something that is
    /// itself named `package` is at hand, a module that `use lib.package` brought, say, the refusal also says how that is written.
    pub(super) fn no_path_behind_package(&self, name: Dotted<'_>) -> crate::message::Message {
        let why = self.why_no_path_behind_package(name);
        // (one full stop stands before the next sentence)
        let stop = match crate::message::antt_syntax::parts(why.found()).ends_with('.') {
            true => "",
            false => ".",
        };
        let (mut why, stop) = match self.a_name_that_is_all_a_modules_path(name, None) {
            Some(a_module) => (crate::message::Message::of(a_module), "."),
            None => (why, stop),
        };
        let spelled = format!("{}.{}", crate::token::Rw::Package.spelling(), name.names);
        let so_named = Dotted::plain(&spelled);
        let at_hand = (self.asked).for_what_only_a_refusal_tells(|| {
            !matches!(self.path_begins(so_named), Begins::Nothing)
                || self.nearest_has_no_members(so_named).is_some()
        });
        if at_hand {
            why.append(format!(
                "{stop} What is named `package` here is written escaped: `{so_named}`"
            ));
        }
        why
    }

    /// The name `q`, under which a file has a module, as a text writes it, between backticks. (Out of line: its callers stand on a text's nest.)
    #[cold]
    #[inline(never)]
    pub(super) fn module_between_ticks(q: &Unmarked<'_>) -> String {
        format!("`{}`", crate::names::written(q.characters()))
    }

    fn why_no_path_behind_package(&self, name: Dotted<'_>) -> crate::message::Message {
        let Some((behind, last)) = name.names.rsplit_once('.') else {
            return format!(
                "`{name}`: behind `package.` stands the whole path of a module, and then a name of it: `package.lib.M.x`"
            )
            .into();
        };
        match self.mentioned {
            None => format!(
                "`{name}`: no module is found by the path `{behind}`: behind `package.` this text names only the modules that its import lines name",
                behind = crate::names::written(behind)
            )
            .into(),
            // (the loader's own reason, where it looked for the module and could not fetch it, or one on the way to it)
            Some(_) => match self.not_had_on_the_way(behind, last, true) {
                Some(not_had) => Self::barred(name, not_had),
                None => format!(
                    "`{name}`: no module is found by the path `{behind}`. Behind `package.` stands the whole path of a module: it begins with the name of this file's library, of a library that it declares as a dependency, or with `Prim`, and goes down by `mod` lines",
                    behind = crate::names::written(behind)
                )
                .into(),
            },
        }
    }

    /// Refuses the dotted `name` if its first name is being declared: that name has no members yet, and hides any module, library or import of its spelling.
    /// So too if it is [`Self::covered_below`], or the host refuses it (with no advice).
    /// The refusal says how the hidden path is written. A name behind `package`, or whose first name is a local variable or a child of this module that nothing hides, passes.
    /// `line`: `None` in a term. Otherwise the definitions that an `unfolding` line belongs to, which are not yet pending; empty after `unfold`.
    /// Call it after [`Self::path_begins`] on `name`. In a term the caller notes the reading; otherwise this does, only before refusing: by that note the loader fetches the module that the advice names.
    pub(super) fn refuse_behind_a_name_that_is_being_declared(
        &mut self,
        name: Dotted<'_>,
        span: Span,
        line: Option<&[TokIx]>,
    ) -> SResult<()> {
        let text = name.names;
        let first = text.split('.').next().unwrap_or(text);
        if self.lookup_local(first).is_some() || name.rooted {
            return Ok(());
        }
        // (before a dot a child comes first, also inside the definition of its spelling; a `where` function hides it, and so does an `open` line)
        let lifted = (self.lookup_pending(first)).is_some_and(|p| p.kind == ResKind::Lifted);
        let covered = self.covered_before_a_dot(text);
        let child = self.own_child_named(first).is_some() && !self.frames.a_table_has(first);
        if child && !lifted && covered.is_none() {
            return Ok(());
        }
        match (self.block_named(first)).filter(|_| !lifted && covered.is_none()) {
            Some((k, beside)) if self.is_below(k).is_some() => {
                let (_, member) = text.split_once('.').unwrap_or_default();
                if !beside.is_some_and(|it| self.has_member(it, member)) {
                    let line = self.line_below(k, span)?;
                    return self.finds_cold(span, |s| {
                        let a_value = match s.lookup_frames(first) {
                            Some(Visible::Global(g)) => s.globals.get(g).kind == GlobalKind::Def,
                            _ => false,
                        };
                        crate::matter::scope::Finding::PathBeginsAtABlockBelow {
                            written: Self::name_spelling(text),
                            block: Self::name_spelling(first).into(),
                            line,
                            project: a_value.then(|| Self::name_spelling(member).into()),
                        }
                    });
                }
            }
            // (a type may be declared beside it)
            Some((_, beside))
                if self.is_declared_beside_its_block(first)
                    && !beside.is_some_and(|it| self.has_member(it, &text[first.len() + 1..])) =>
            {
                return Ok(());
            }
            _ => {}
        }
        let declared = self.lookup_pending(first).is_some()
            || line.is_some_and(|below| below.iter().any(|b| first == self.text(*b)));
        if !declared && self.hidden.why(first).is_none() && covered.is_none() {
            return Ok(());
        }
        if line.is_some() {
            self.asked.was_the_reading_of(name, span);
        }
        let below = covered.filter(|_| !declared);
        let refused = self.refuse_hidden_as((first, text, span), false, below);
        let refused = refused.and_then(|()| {
            let why = format!(
                "`{text}`: `{first}` is being declared here, so `{first}.` names nothing here",
                text = crate::names::shown(&text),
                first = crate::names::shown(&first)
            );
            self.not_meant(first, span, why.into())
        });
        refused.map_err(|mut e| {
            let written = self.written_past_what_hides_it(text);
            if let Some(written) = written.filter(|_| !self.the_host_refuses(first)) {
                e.message.advise(format!(
                    "what `{}` hides {written}",
                    crate::names::shown(&first)
                ));
            }
            e
        })
    }

    /// If the path of which `begins` tells comes to a value and names are left: those names, `x.y` of `M.d.x.y`. Such a value is a definition. A constructor and a
    /// member have no fields: names behind those are refused as a path's.
    fn names_behind_a_value<'x>(&self, begins: &Begins<'x>) -> Option<&'x str> {
        let (Begins::Modules(_, rest) | Begins::Own(rest)) = begins else {
            return None;
        };
        let (item, labels) = rest.split_once('.')?;
        let value = match begins {
            Begins::Modules(table, _) if self.has_a_block(Some(table), item) => return None,
            Begins::Modules(table, _) => match self.asked.named(table, item)[..] {
                [row] if !self.asked.is_namespace(table, row) => row.global,
                _ => return None,
            },
            _ if self.has_a_block(None, item) => return None,
            _ => match self.frames.of_the_module(item)? {
                (_, Visible::Global(g)) if !self.globals.looks().is_namespace(*g) => *g,
                _ => return None,
            },
        };
        (self.globals.get(value).kind == GlobalKind::Def).then_some(labels)
    }

    /// A dotted name as an item of a sequence. A function of its own, never inlined: it recurses into
    /// nothing, and its messages' temporaries must not be in `seq_item`'s frame.
    #[inline(never)]
    pub(super) fn item_qname(&mut self, t: TokIx, span: Span) -> SResult<Named> {
        Ok({
            let name = self.dotted(t);
            let text = name.names;
            self.refuse_for_the_host(name, span)?;
            if !name.rooted
                && !self.pattern_mode
                && let Some(LentAs {
                    read: 2..,
                    a_member,
                    ..
                }) = self.lent_as(text)
            {
                if let Some((end, _)) = a_member.and_then(|n| text.match_indices('.').nth(n - 1)) {
                    return self.finds_cold(span, |_| {
                        crate::matter::scope::Finding::LentNameIsAMemberToo {
                            written: Self::dotted_name(name),
                            owner: Self::dotted_name(Dotted::plain(&text[..end])),
                        }
                    });
                }
                return Ok(Named::Term(self.projections(text, span, "")?));
            }
            let begins = self.path_read(name, span)?;
            if let Begins::Modules(table, rest) = &begins
                && self.begins_an_operator((name, self.text(t), span), (table, rest))?
            {
                return Ok(Named::Part);
            }
            // (In a term a path ends at its first value, and the names behind that are projections: `M.d.x` is `(M.d).x`.)
            if !self.pattern_mode
                && let Some(labels) = self.names_behind_a_value(&begins)
            {
                let names = &text[..text.len() - labels.len() - 1];
                let mut segments = crate::token::segments(self.src, span).peekable();
                let last = segments.nth(names.matches('.').count() + usize::from(name.rooted));
                let end = last.expect("so many were read").span.end;
                let at = Span::new(span.start as usize, end as usize);
                let path = Dotted { names, ..name };
                // (A term that a front end hands over goes down no `mod` line, and no walk goes from a row to a mount at the top. To read the field there would
                // give the text a second meaning.)
                if let Begins::Modules(table, rest) = &begins
                    && let (Some((item, _)), Some((way, _))) =
                        (rest.split_once('.'), rest.rsplit_once('.'))
                    && (self.asked.is_beside_a_child(table, item)
                        || self.a_mount_lies_on(&format!("{}.{way}", table.module)))
                {
                    return self.finds_cold(span, |s| {
                        crate::matter::scope::Finding::PathGoesToAChildThatIsNotInReach {
                            written: Self::dotted_name(name),
                            definition: Self::dotted_name(path),
                            labels: Box::new(Self::dotted_name(Dotted::plain(labels))),
                            module: Box::new(s.module_had(table)),
                        }
                    });
                }
                let begins = self.path_read(path, at)?;
                if let Named::Term(value) = self.what_a_path_names(begins, path, at)? {
                    let mut said = format!(
                        "`{name}` is read as a projection from `{path}`, which is no module and has no members"
                    );
                    let dot = (!name.rooted).then(|| names.matches('.').count() + 1);
                    if let Some(dashed) = dot.and_then(|dot| self.noted_with_a_dash(text, dot)) {
                        said = format!("{said}. {dashed}");
                    }
                    let label = segments.peek().expect("names are left").span;
                    self.patterns_read.push(PatternRead {
                        at: at.join(label),
                        said,
                        there_only: true,
                        always: false,
                        of_a_constant: None,
                        constructor: None,
                    });
                    return Ok(Named::Term(self.projected(value, segments, span)));
                }
            }
            (self.what_a_path_names(begins, name, span)).map_err(|mut refusal| {
                if let Some(advice) = self.with_a_dash(text).filter(|_| !name.rooted) {
                    refusal.message.advise_perhaps(advice);
                }
                refusal
            })?
        })
    }

    /// What the dotted `name` at `span` of a term or a pattern begins with. (Above a declaration of the spelling a module's qualifier is meant. From the declaration's first line on the name
    /// hides it, as whatever a block binds does: [`Self::path_begins`].)
    fn path_read<'x>(&mut self, name: Dotted<'x>, span: Span) -> SResult<Begins<'x>> {
        let begins = self.path_begins(name);
        self.asked.was_the_reading_of(name, span);
        self.what_the_walk_met_covered_stands_at(span);
        self.refuse_behind_a_name_that_is_being_declared(name, span, None)?;
        Ok(begins)
    }

    /// What the dotted `name` at `span` means, which begins as `begins` says.
    fn what_a_path_names(
