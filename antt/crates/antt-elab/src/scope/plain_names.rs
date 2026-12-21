// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a name with no dot refers to, and the refusal of one that is not in scope.

use super::*;
use layers::{Below, Takes};

impl<'a, 't> Scoper<'a, 't> {
    /// In a pattern, the names that do not bind: the members of the group being defined (the function itself
    /// heads its clauses; a sibling is an error later), and what [`Self::may_be_a_constructor`] holds of.
    pub(super) fn is_pattern_head(&self, text: &str) -> bool {
        self.lookup_pending(text).is_some() || self.may_be_a_constructor(text)
    }

    /// Refuses a pattern's variable that is spelled like a constructor which a named block hides.
    #[inline(never)]
    pub(super) fn no_table_hides_a_constructor(&self, text: &str, at: Span) -> SResult<()> {
        let a_table = |(at, f): (_, &Frame<'_>)| f.block.is_some() && f.has_a_module(at, text);
        let hidden = (self.frames.means_past(text, true))
            .filter(|_| self.frames.outward().any(a_table) && self.lookup_frames(text).is_none());
        match hidden.is_some_and(|it| self.may_head_a_pattern(&it.it)) {
            true => self.err(at, self.is_not_in_scope(text)),
            false => Ok(()),
        }
    }

    /// Whether the blocks and imports make `text` a constructor's name, or leave it ambiguous between a
    /// constructor and something else (to use it is then an error, in a pattern too).
    fn may_be_a_constructor(&self, text: &str) -> bool {
        // (The answer goes by what the header brings under the spelling, also where it is "no": a definition that a line brings hides a
        // constructor of the prelude, so that a pattern binds the name. So whoever asks has used the line, and the look-up notes it.)
        // (a name that the host refuses does not turn a constructor's pattern into a variable: the pattern is refused)
        let behind =
            || (self.header().imports.denotes(text)).filter(|_| self.the_host_refuses(text));
        (self.lookup_frames(text).or_else(|| behind().cloned()))
            .is_some_and(|it| self.may_head_a_pattern(&it))
    }

    /// Whether `meant` is a constructor or a `pattern abbrev`, or may be one.
    pub(super) fn may_head_a_pattern(&self, meant: &Visible) -> bool {
        let is_con = |g: &GlobalId| {
            matches!(self.globals.get(*g).kind, GlobalKind::Con { .. })
                || self.globals.looks().is_a_pattern(*g)
        };
        match meant {
            Visible::Cons(_) => true,
            Visible::Global(g) => self.globals.looks().is_a_pattern(*g),
            Visible::Ambiguous(gs) => gs.iter().any(is_con),
            Visible::Where(_) | Visible::Opened(_) => false,
        }
    }

    /// For a name in a place that only binds (a component of a λ's or a `let`'s tuple pattern, the names of `(x → h)`): the
    /// refusal if the name means a constructor here, since a variable so called reads as a match.
    pub(super) fn binds_no_constructor(
        &mut self,
        t: TokIx,
        place: &crate::matter::scope::OnlyBindsNames,
    ) -> SResult<()> {
        let text = self.text(t);
        let con = match self.lookup_pending(text) {
            Some(p) => p.kind == ResKind::Con,
            None => self.may_be_a_constructor(text),
        };
        if self.lookup_local(text).is_some() || self.the_host_refuses(text) || !con {
            return Ok(());
        }
        if matches!(self.lookup_frames(text), Some(Visible::Ambiguous(_))) {
            // (the error of its use)
            self.name(t, self.span(t))?;
        }
        self.finds_cold(self.span(t), |s| {
            crate::matter::scope::Finding::ConstructorWhereNamesAreBound {
                constructor: s.named_at(t),
                place: place.clone(),
                pattern_abbrev: s.lookup_pending(text).is_none()
                    && matches!(s.lookup_frames(text), Some(Visible::Global(_))),
            }
        })
    }

    /// Read by `read` the part of a declaration that comes before `names` are in scope, with them hidden
    /// ([`Hidden::Own`]): `part` says which part that is. A name of a `mutual` block is in scope there
    /// already, as its siblings are, and means itself. For the names that a declaration brings into the file's scope;
    /// a record's field is a label, and is not hidden in its own type.
    pub(super) fn before_in_scope<T>(
        &mut self,
        names: &[TokIx],
        part: crate::matter::scope::OwnPart,
        read: impl FnOnce(&mut Self) -> SResult<T>,
    ) -> SResult<T> {
        let hidden_before = self.hidden.len();
        for &name in names {
            if self.lookup_pending(self.text(name)).is_none() {
                (self.hidden).push(self.text(name).to_string(), Hidden::Own(part));
            }
        }
        let r = read(self);
        self.hidden.truncate(hidden_before);
        r
    }

    /// The refusal of `written` at `span` if `name` is [`Self::hidden`] here (not a constructor's, in its own type, that other types share), or is [`Self::covered_below`]: `written` is `name`, or a dotted name
    /// that begins with it. For a name that no binder has taken.
    pub(super) fn refuse_hidden(&self, name: &str, written: &str, span: Span) -> SResult<()> {
        self.refuse_hidden_as((name, written, span), false, self.covered_below(name))
    }

    /// `to_unfold`: as for [`Self::not_meant_either`]. `below`: what takes the name further down.
    pub(super) fn refuse_hidden_as(
        &self,
        (name, written, span): (&str, &str, Span),
        to_unfold: bool,
        below: Option<(TokIx, Takes, usize)>,
    ) -> SResult<()> {
        let hidden = self.is_hidden(name);
        let below = below.filter(|_| !hidden);
        if !hidden && below.is_none() {
            return Ok(());
        }
        self.finds_cold(span, |s| {
            let mut what = Box::new(s.unbound(written));
            if let Some((below, takes, at)) = below {
                let line = s.lines().line_col(s.src, s.span(below).start).0 as u64;
                what.name = Self::name_spelling(name);
                what.why = match takes.declares() {
                    true if at > FILE && s.lookup_blocks(name).is_some() => {
                        crate::matter::scope::Unbound::TakenByTheBlockFurtherDown { line }
                    }
                    true => crate::matter::scope::Unbound::DeclaredFurtherDown { line },
                    false => crate::matter::scope::Unbound::OpenedFurtherDown { line },
                };
            }
            what.also = (s.not_meant_either(name, to_unfold)).filter(|_| !s.the_host_refuses(name));
            crate::matter::scope::Finding::NotInScope { what }
        })
    }

    fn is_hidden(&self, name: &str) -> bool {
        let shared = |why| {
            why == Hidden::Own(crate::matter::scope::OwnPart::Type)
                && self.frames.constructors(name).is_some()
        };
        self.hidden.why(name).is_some_and(|why| !shared(why))
    }

    /// Whether [`Self::refuse_hidden`] refuses `name`.
    pub(super) fn is_refused_here(&self, name: &str) -> bool {
        self.is_hidden(name) || self.covered_below(name).is_some()
    }

    /// [`Self::is_refused_here`] of an operator's part. A declaration further down does not count: from there on the part is refused as a name too.
    pub(super) fn is_refused_beside_an_operator(&self, part: &str) -> bool {
        self.is_hidden(part)
            || (self.covered_below(part))
                .is_some_and(|it| !it.1.declares() || self.is_the_preludes(part))
    }

    /// What `name`, a name to unfold, means with no variable in scope. It is refused if it is being declared, is taken further down, or the host refuses it.
    pub(super) fn declared_above(&self, name: &str, span: Span) -> SResult<Option<Visible>> {
        let declared = self.is_hidden(name) && !self.the_host_refuses(name);
        if self.lookup_pending(name).is_none() && !declared {
            self.refuse_hidden_as((name, name, span), true, self.covered_below(name))?;
            return Ok(self.lookup_frames(name));
        }
        self.finds_cold(span, |s| {
            let mut what = Box::new(s.unbound(name));
            what.why = crate::matter::scope::Unbound::UnfoldedInItsOwnDeclaration;
            what.also = s.not_meant_either(name, true);
            crate::matter::scope::Finding::NotInScope { what }
        })
    }

    /// Whether `name` came with the prelude, and no line has asked for anything so named.
    pub(super) fn is_the_preludes(&self, name: &str) -> bool {
        let header = &self.header().imports;
        (self.frames.means(name)).is_some_and(|it| !header.is_asked_for(name, it.at > HEADER))
    }

    /// The names that the `open` and `use` lines of the block `decls` bring.
    pub(super) fn opened_by(&self, decls: &[DeclId]) -> Below<'a> {
        let names = |d: &DeclId| match self.marks(*d) {
            (_, d) if let cst::Decl::Open(o) = self.cst.decl(d) => {
                Vec::from_iter((o.using.items.iter()).map(|it| (it.local(), Takes::Open)))
            }
            (marks, d) if let cst::Decl::Use(u) = self.cst.decl(d) => {
                let public = marks.public.is_some();
                let takes = |it: cst::UseLeaf| {
                    let itself = |path| self.text(path) == self.text(it.path) && it.alias.is_none();
                    let takes = match (it.groups.first(), &u.applied) {
                        (None, _) => Takes::Alias,
                        (Some(path), None) => Takes::Line(public, itself(*path)),
                        (Some(path), Some(_)) => Takes::Applied(public, itself(*path)),
                    };
                    (it.local(), takes)
                };
                let named = |it: &cst::UseLeaf| u.in_the_body && !it.glob(self.src, self.toks);
                let all = u.leaves(false, false).into_iter();
                all.filter(named).map(takes).collect()
            }
            _ => Vec::new(),
        };
        self.by_name(decls.iter().flat_map(names))
    }

    pub(super) fn by_name(&self, all: impl Iterator<Item = (TokIx, Takes)>) -> Below<'a> {
        let mut below = Below::default();
        all.for_each(|it| below.entry(self.last_name(it.0)).or_default().push(it));
        below
    }

    /// The line that brings `names` is being read.
    pub(super) fn uncover(&mut self, names: impl Iterator<Item = TokIx>) {
        for at in names {
            self.frames.uncover(self.last_name(at), |it| it.0 == at);
        }
    }

    /// [`Frames::below`]. A name that is being declared is never taken.
    pub(super) fn covered_below(&self, name: &str) -> Option<(TokIx, Takes, usize)> {
        (self.frames.below(name)).filter(|_| self.lookup_pending(name).is_none())
    }

    /// Whether the `row` of `table` gives its item what `name` gives it here.
    pub(super) fn passes_alike(&self, table: &ModuleExports, row: &Import, name: &str) -> bool {
        self.is_a_constructor(row.global)
            || table.passes(row) == self.frames.passes(name, row.global)
    }

    /// The refusal `why` of a use of `name`, which the file is declaring. If something else has the spelling, it is
    /// not meant in silence: one more sentence says whose it is and how to mean it.
    pub(super) fn not_meant(
        &self,
        name: &str,
        span: Span,
        mut why: crate::message::Parts,
    ) -> SResult<()> {
        let others = match self.lookup_frames(name) {
            Some(Visible::Global(g)) => vec![g],
            Some(Visible::Cons(gs) | Visible::Ambiguous(gs)) => gs,
            Some(Visible::Where(_) | Visible::Opened(_)) => Vec::new(),
            None if self.frames.qualifier(name).is_some() => {
                why.push(format!(
                    ". `{name}` also names a module here, which is not meant either: bring the module in `as` another name",
                    name = crate::names::shown(&name)
                ));
                return self.err(span, why);
            }
            None => return self.err(span, why),
        };
        // (each as its module exports it: an import may have renamed it)
        let mut qualified: Vec<String> = (others.iter())
            .filter_map(|g| {
                (self.frames.qualifiers().into_iter()).find_map(|(q, e)| {
                    let export = (self.asked.all_of(e).names().iter()).find(|i| i.global == *g)?;
                    (self.passes_alike(e, export, name)).then(|| format!("{q}.{}", export.spelling))
                })
            })
            .collect();
        let imported = !qualified.is_empty();
        // (a qualifier of the hidden spelling is hidden with it)
        qualified.retain(|q| q.split('.').next() != Some(name));
        let name = crate::names::shown(&name);
        why.push(match (imported, qualified.is_empty()) {
            (true, false) => crate::m![
                ". A ",
                crate::message::Notion::IMPORT_LINE,
                format!(
                    " or the prelude also brings a `{name}`, which is not meant here either: to mean it, write {}",
                    (qualified.iter().map(|q| format!("`{}`", crate::names::shown(q)))).collect::<Vec<_>>().join(" or ")
                )
            ],
            (true, true) => crate::m![
                ". A ",
                crate::message::Notion::IMPORT_LINE,
                format!(" also brings a `{name}`, which is not meant here either, and its module is brought in under `{name}` too: to mean it, bring the module in `as` another name and write it qualified by that")
            ],
            (false, _) => format!(". This file also has another `{name}`, which is not meant here either: rename one of the two").into(),
        });
        self.err(span, why)
    }

    /// The path before a list of this file's header that takes names from the module at `q`, a path from a library's name on: as the file writes it, which may be
    /// short or behind `package.`. With no such list: as a new line would write it.
    pub(super) fn group_as_written(&self, q: &str) -> String {
        let leaves = self.whole.uses();
        let written = leaves.iter().find_map(|leaf| {
            if !self.stands_in_a_group_of(leaf, q) {
                return None;
            }
            let groups: Vec<&str> = (leaf.groups.iter())
                .map(|group| self.toks.written(self.src, *group))
                .collect();
            Some(match leaf.rooted(self.src, self.toks) {
                true => format!("package.{}", groups.join(".")),
                false => groups.join("."),
            })
        });
        written.unwrap_or_else(|| self.on_a_line(q))
    }

    fn stands_in_a_group_of(&self, leaf: &cst::UseLeaf, q: &str) -> bool {
        let whole = self.path_from_a_library_on(leaf).0;
        let group = whole.strip_suffix(&format!(".{}", self.text(leaf.path)));
        !leaf.groups.is_empty() && group.map(Unmarked::of) == Some(Unmarked::of(q))
    }

    /// The line that brings `name` in from the module that a `use` line of this file names as `q`.
    pub(super) fn line_bringing(&self, q: &str, name: &str) -> crate::message::Import {
        let whole = (self.taken_from.get(&Unmarked::of(q))).map_or(q, |e| e.module.as_str());
        let line = crate::message::Import::of(whole, name);
        match self.applied_as_written(q, name) {
            Some((applied, _)) => line.by_the_path_as_written(&applied),
            None => line.by_the_path(q),
        }
    }

    /// The module's path in the advised line, if not `q`; and whether the file has a list of names that begins so. It is copied from a line whose names hold here, and that applies the
