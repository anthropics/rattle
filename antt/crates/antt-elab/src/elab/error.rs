
























































































































                            is: SideIs::Expected,
                            is: SideIs::Found,
                            term: ShownTerm::try_of(actual)?,
                            term: ShownTerm::try_of(expected)?,
                        &crate::matter::Compared::Types,
                        compared: crate::matter::Compared::Types,
                        is: one.0.clone(),
                        is: other.0.clone(),
                        message,
                        one: Side {
                        other: Side {
                        sides,
                        term: ShownTerm::try_of(one.1)?,
                        term: ShownTerm::try_of(other.1)?,
                        },
                        },
                    "the matter's `{name}` is not the error's, {}",
                    && new.places() == old.places(),
                    )
                    *side,
                    == text.with_strings_joined(),
                    actual: ShownTerm::try_of(&actual)?,
                    actual_further: ShownTerm::try_of(&further[1])?,
                    begin_with_where_the_sides_differ(
                    compared: compared.clone(),
                    expected: ShownTerm::try_of(&expected)?,
                    expected_further: ShownTerm::try_of(&further[0])?,
                    let sides = [(&SideIs::Expected, expected), (&SideIs::Found, actual)];
                    matter.code()
                    one: Side {
                    other: Side {
                    Some(crate::matter::Added::WhereTheSidesDiffer {
                    term.part(),
                    use crate::matter::SideIs;
                    use crate::matter::{ShownTerm, Side, SideIs};
                    })
                    },
                    },
                "a converted clause says other than it did:\n new {:?} {:?}\n old {:?} {:?}",
                "a converted place says other than it did:\n new {:?}\n old {:?}",
                "a reason's data says other than its text:\n data {:?}\n text {:?}",
                "actual" => &sides.actual,
                "expected" => &sides.expected,
                "reason HELD-TO-ITS-TEXT {}",
                (ElabErrorKind::Internal, None)
                (kind, limits.min_by_key(|limit| limit.rank()))
                );
                _ => return,
                actual,
                alike_as_quoted: false,
                as_solved: false,
                assert_eq!(
                begin_with_where_the_sides_differ(message, &compared, sides)
                begin_with_where_the_sides_differ_further_on(message, [&expected, &actual], further)
                crate::matter::reason::in_words(&held.said).with_strings_joined()
                crate::message::note_an_audit(format_args!("{} OLD-BESIDE-NEW", matter.code()));
                ElabErrorKind::Scope
                expected,
                held.said,
                held.said.len()
                let further = [&further[0], &further[1]];
                let limits = e.message.not_had().filter_map(|why| why.limit());
                let sides = [(&one.0, one.1), (&other.0, other.1)];
                matches!(part, Part::Term(it) | Part::Clipped(it, _) if std::sync::Arc::ptr_eq(it, print))
                new.message,
                new.message.with_strings_joined() == old.with_strings_joined(),
                new.places(),
                new.text,
                new.text.with_strings_joined() == old.text.with_strings_joined()
                old
                old.places()
                old.text,
                said: crate::matter::NotYet::of(what, text.clone()),
                self.related.push(it);
                Some(crate::matter::Added::WhereTheSidesDiffer {
                Some(crate::matter::Added::WhereTheSidesDifferFurtherOn {
                text
                unfolded_first: None,
                use crate::matter::ShownTerm;
                use crate::matter::{ShownTerm, Side};
                | ElabErrorKind::KernelRejected(antt_terms::ErrorKind::Internal)
                | ElabErrorKind::KernelRejected(antt_terms::ErrorKind::ResourceLimit)
                |message| {
                || (it.plain() == shown.plain() && !it.plain().nodes().any(is_cut))
                || {
                })
                })
                },
                },
            "a refusal of the kind `ResourceLimit` does not say which limit was met (`ElabError::limited_by`): {}",
            && self.also.as_ref().is_none_or(|others| others.0.is_empty())
            && self.can_be_gone_past()
            && self.kind != ElabErrorKind::DependsOnUnadmitted
            && self.open == u32::MAX
            (!places.is_empty() || !said.is_empty()).then(|| Box::new(Held { places, said }));
            (e.message.found().iter().chain(sides.flatten())).any(|part| {
            ));
            );
            );
            );
            );
            .and_then(|matter| matter.by_a_tactic());
            .matter()
            .message
            .then(|| crate::matter::resource_limit::met_by(&e.message));
            .then_some(antt_terms::syntax::MetaId(self.open))
            // (one line for each place that was held to its old expression: how often this has looked is a figure of its own)
            // (this one finds no fault here: the declaration is skipped for another's sake)
            // (Where one string ends and the next begins is no part of what is said: `m!` makes a part of each piece, and a wording one of all that follow one another. But for a
            // message with a plain reading, which is compared as it is.)
            [antt_terms::error::Part::Limit(met)] => Some(LimitMet(*met)),
            _ => (None, &[]),
            _ => None,
            _ => None,
            alike_as_quoted = self.message.adding(
            also: None,
            also: None,
            arena: 0,
            arena: 0,
            assert!(
            assert!(
            assert!(
            Box::new(Sides {
            change(self);
            crate::error::SyntaxErrorKind::Layout => ElabErrorKind::Layout,
            crate::error::SyntaxErrorKind::Parse => ElabErrorKind::Parse,
            crate::error::SyntaxErrorKind::ResourceLimit => ElabErrorKind::ResourceLimit,
            crate::matter::Outstanding::HintInPlaceOfAReason,
            crate::message::note_an_audit(format_args!(
            crate::message::note_an_audit(format_args!("{form} CLAUSE-HELD-TO-ITS-OLD-WORDS"));
            crate::message::Part::MayDo(may),
            crate::scope::ScopeErrorKind::Internal => ElabErrorKind::Internal,
            crate::scope::ScopeErrorKind::ResourceLimit => ElabErrorKind::ResourceLimit,
            crate::scope::ScopeErrorKind::Scope | crate::scope::ScopeErrorKind::NotChecked => {
            cut_short: None,
            cut_short: None,
            ElabErrorKind::ClauseNotConfirmed | ElabErrorKind::ResourceLimit
            ElabErrorKind::Internal
            ElabErrorKind::KernelRejected(k) => format!("{k:?}"),
            ElabErrorKind::ResourceLimit
            ElabErrorKind::Scope => {
            ElabErrorKind::Scope if e.message.not_had().any(|why| why.is_a_bug_of_antts()) => {
            false => name.clone(),
            false => vec![crate::matter::reason::Clause::InWords {
            held.places.extend(more.places);
            held.said.extend(more.said);
            hint,
            if !self.related.contains(&it) {
            if let (crate::matter::Data::Term(term), Some(side)) = (datum.data(), side) {
            if let Some(matter) = new.message.matter() {
            if matches!(**it, Finding::NotDeterminedByTheWhereBlock { .. }))
            k => format!("{k:?}"),
            kind => (kind, None),
            kind,
            kind: ElabErrorKind::DependsOnUnadmitted,
            let (text, more) = more.apart();
            let held = self.held.get_or_insert_default();
            let it = Related::NotInScope { name };
            let name = crate::names::shown(&name).into_owned();
            let old = old();
            let old = old();
            let side = match name {
            let sides = (e.sides.iter()).flat_map(|it| [&it.expected, &it.actual]);
            limit: None,
            limit: None,
            Limit::Arena => "term-arena",
            Limit::Arena | Limit::Memory => 1,
            Limit::Body => "body-not-loaded",
            Limit::Body => 0,
            Limit::Bytes => "memory-limit",
            Limit::Bytes | Limit::Rows | Limit::Ids => 3,
            Limit::Ids => "ids",
            Limit::Memory => "memory",
            Limit::Rows => "rows",
            Limit::Stack => "stack",
            Limit::Stack => 2,
            Limit::Steps => "steps",
            Limit::Steps | Limit::Toil => 4,
            Limit::Toil => "toil",
            message: message.into(),
            message: message.into(),
            name: None,
            name: Some(name.into()),
            Node::Def(Known(it), levels)
            Node::Type(level) => (None, std::slice::from_ref(level)),
            on_natives: false,
            on_unfolding: false,
            open: u32::MAX,
            open: u32::MAX,
            open_is_a_level: false,
            open_is_a_level: false,
            refused: refused_by_the_kernel((e.kind, limit), e.message.as_str().into()),
            related: Vec::new(),
            related: Vec::new(),
            Related::Decided { .. }
            Related::HeadOf(it) if is_it(&it.shown) => it.call.as_ref(),
            Related::Introduced { name, .. } => Some(name.as_str()),
            Resource::Body => Limit::Body,
            Resource::Ids => Limit::Ids,
            Resource::Memory => Limit::Memory,
            Resource::Rows => Limit::Rows,
            Resource::Stack => Limit::Stack,
            Resource::Steps => Limit::Steps,
            Resource::StoreBytes => Limit::Bytes,
            Resource::TermArena(_) => Limit::Arena,
            Resource::Toil => Limit::Toil,
            return format!("{}: {}", self.kind.name(), self.words());
            return Legend::default();
            return more;
            return;
            return;
            self.also.get_or_insert_default().0.extend(others);
            self.arena = tree.wrapping_add(1);
            self.held.get_or_insert_default().places.extend(places);
            self.kind,
            self.kind,
            self.kind,
            self.kind.clone(),
            self.limit.is_some() || !of_a_limits_kind,
            self.message.of_the_hosts(handle);
            self.text.push("; ");
            self.text.push(text.strip_prefix(" — ").unwrap_or(text));
            self.words()
            sides.alike_as_quoted = alike_as_quoted;
            sides.alike_as_quoted = alike_as_quoted;
            sides.as_solved = as_solved;
            sides.unfolded_first = calls;
            sides: None,
            sides: None,
            Some(clause).filter(|it| !it.is_empty() && !crate::report::shows_nothing(it))
            span,
            span,
            std::ptr::eq(it, shown)
            told_before,
            true => format!("({name} : 𝕀)"),
            true => Vec::new(),
            unfolds: Vec::new(),
            Vec::new(),
            whose: crate::matter::reason::Reason(Vec::new()),
            | Node::DataTy(it, levels)
            | Node::RecordTy(it, levels) => (Some(&it.name), levels),
            | Related::Abstract { .. }
            | Related::Beneath { .. }
            | Related::Clause { .. }
            | Related::Guessed { .. }
            | Related::HeadOf(_) => None,
            | Related::NotInScope { .. }
            | Related::PartLeft(_)
            | Related::PartOfTheGoal(_)
            | Related::Pattern { .. }
            | Related::RefusedAt { .. }
            | Related::Unlike { .. }
            |message| {
            |message| {
            || self.at_a_limit()
            || self.blames_antt())
            || {
            || {
            }
            }
            }
            }
            }
            }
            })
            })
            },
            },
            },
            },
            };
            }],
        !(matches!(
        !(self.could_not_tell() || self.blames_antt())
        "internal error: {what}. This is a bug in antt, not in this file. Please report it, with the file"
        &self,
        &self,
        &self,
        &self,
        (crate::matter::reason::Reason(held.said), held.places)
        (crate::matter::reason::Reason(held.said), held.places)
        (self.message.advice()).map(crate::message::antt_syntax::parts)
        (self.message.matter()).is_some_and(|matter| matter.kind() != self.kind)
        (self.open != u32::MAX && !self.open_is_a_level)
        (self.open, self.open_is_a_level) = (m.0, false);
        (self.open, self.open_is_a_level) = (p.0, true);
        (self.open_is_a_level).then_some(antt_terms::level::LevelParam(self.open))
        (self.text, self.held.map(|held| *held).unwrap_or_default())
        (self.the_others().filter(|e| e.span == at)).for_each(change);
        (text, held.places)
        )
        )
        ) || self.cut_short.is_some()
        ))
        );
        );
        );
        );
        .collect();
        .collect();
        .filter_map(ShownTerm::try_of)
        .into();
        .map(|(name, dimension)| match dimension {
        .map(|[one, other]| where_the_types_differ(&one, &other, false));
        .map(|[one, other]| where_the_types_differ(&one, &other, true))
        .map(|clause| {
        // (mostly the stack; the builder's bounds on nesting stand in for it)
        // (the parser's one limit is the stack)
        // (two long terms can be cut to equal copies)
        // A path of the text leads through a module that the file cannot have, for a reason that says nothing against any text: a limit or a bug of antt's stopped the module. Then
        // this refusal says nothing against the text either. Of several limits, the one that a verdict goes by.
        /// none if the steps did not suffice, or for a parameter of a `module _` block that the definition does not use and the call came without
        /// the call that the argument unfolds to; not sought for the arguments of that call
        [one, other]: [(crate::matter::SideIs, &crate::message::Part); 2],
        actual: crate::message::Part,
        actual: Option<crate::message::Part>,
        actual: Option<crate::message::Part>,
        Arena,
        around: usize,
        around: usize,
        around: usize,
        assert!(
        at: Span,
        AtACeiling,
        beneath: String,
        binders: binders.clone(),
        BoundaryMismatch,
        by.is_some_and(|by| matches!(by.class(), NothingFound | BoundMet))
        ByALimit,
        Bytes,
        call: Option<Call>,
        calls: Option<[crate::message::Part; 2]>,
        CannotInfer,
        ClauseNotConfirmed,
        compared: crate::matter::Compared,
        const LEFT_OUT: u32 = antt_terms::quote::LEFT_OUT.0;
        ConstructorArity,
        ConstructorOfWrongType,
        crate::matter::HeldMessage::of(self.kind, self.message)
        crate::message::antt_syntax::message(&self.message).into()
        crate::message::antt_syntax::message(&self.message.plain())
        crate::message::antt_syntax::message_placing(&self.message, written)
        crate::report::laid_out(&self.message, around)
        crate::report::laid_out_placing(&self.message, around, written)
        crate::report::laid_out_spelling(&self.message, around, spelled)
        crate::report::laid_out_spelling(&self.message.without_the_advice(), around, spelled)
        crate::report::where_they_differ(compared.words(), (one.0.words(), x), (other.0.words(), y))
        debug_assert!(!text.is_empty() || places.is_empty());
        DependsOnUnadmitted,
        describe: String,
        ElabError {
        ElabError {
        ElabError::new(ElabErrorKind::Internal, span, blaming_antt(what))
        ElabError::new(kind, e.span, e.message).limited_by(met.or(for_want_of))
        ElabError::new(kind, e.span, e.message).limited_by(stack)
        ElabError::new(matter.kind(), span, crate::message::Message::of(matter))
        ElabError::of(span, finding(reason)).with_related(places)
        ElabError::of(span, finding).limited_by(limit)
        expected: crate::message::Part,
        expected: Option<crate::message::Part>,
        expected: Option<crate::message::Part>,
        ExpectedDataType,
        ExpectedFunctionType,
        ExpectedRecord,
        ExpectedType,
        false => crate::report::where_they_differ("types", sides.0, sides.1),
        finding: impl FnOnce(crate::matter::HeldMessage) -> M,
        finding: impl FnOnce(crate::matter::reason::Reason) -> F,
        for name in names {
        format!("{l}:{c}: {}: {}", self.kind.name(), self.words())
        further: &[crate::message::Part; 2],
        Ids,
        if !crate::message::AUDITED {
        if !more.is_empty() {
        if !places.is_empty() {
        if crate::message::AUDITED {
        if crate::message::AUDITED {
        if crate::message::AUDITED {
        if let (Some(expected), Some(actual)) = (&expected, &actual) {
        if let crate::span::Placed::Ticket(_) = self.span.placed() {
        if let Some(handle) = hosts {
        if let Some(sides) = &mut self.sides {
        if let Some(sides) = &mut self.sides {
        if let Some(sides) = &mut told.sides {
        if let Some(sides) = &mut told.sides {
        if others.peek().is_some() {
        if self.arena == 0 {
        if self.is_empty() {
        if self.span == at {
        if text.is_empty() {
        ImplicitNotDetermined,
        ImplicitRequired,
        IndexEquationNotSolved,
        Internal,
        KernelRejected(kind),
        kind,
        kind: ElabErrorKind,
        Layout,
        Legend { text, held }
        Legend::made(text, places, said)
        Legend::made(text, places, said)
        Legend::new(
        let (hint, _) = Legend::may_do(hint).into_parts();
        let (kind, for_want_of) = match kind {
        let (l, c) = LineMap::new(src).line_col(src, self.span.start);
        let (reason, places) = self.into_reason();
        let (Some(matter), Some(sides)) = (self.message.matter(), &self.sides) else {
        let (text, held) = self.apart();
        let (text, held) = self.apart();
        let alike_as_quoted = self.message.adding(
        let by = (self.message.matter()).and_then(|matter| matter.by_a_tactic());
        let by = self
        let calls = self.sides.as_ref()?.unfolded_first.as_ref()?;
        let finding = crate::matter::depends_on_unadmitted::Finding::NotAdmitted { item };
        let finding = crate::matter::kernel_rejected::Finding::RefusedByTheKernel {
        let form = crate::matter::Shaped::variant(&said);
        let held =
        let held = self.apart().1;
        let holds = |e: &&ElabError| {
        let hosts = told_before.hosts();
        let is_cut = |node: &Node| matches!(node, Cut | TooLong(_) | Uncopied | Meta(LEFT_OUT));
        let is_it = |it: &antt_text::show::Term| {
        let item = super::named_bare_with_no_whole_name(name);
        let kind = match e.kind {
        let kind = match e.kind {
        let limit = e.limit.map(Limit::of);
        let matter = finding(crate::matter::HeldMessage::of(
        let matter = matter.into();
        let may = Box::new(crate::message::MayDo {
        let met = (kind == ElabErrorKind::ResourceLimit)
        let mut alike_as_quoted = false;
        let mut others = (others.into_iter().flat_map(ElabError::with_the_others)).peekable();
        let mut refusal = ElabError::depends_on(span, name, ElabError::of(span, finding).message);
        let mut told = self.with_sides_as_data(expected, actual);
        let mut told = self.with_sides_as_data(Some(expected), Some(actual));
        let new = ElabError::of(span, matter);
        let new = Legend::of(said, places);
        let of_a_limits_kind = matches!(
        let others = self.also.take().map_or_else(Vec::new, |others| others.0);
        let said = match text.is_empty() {
        let said = vec![said];
        let side = self.sides.as_ref()?.actual.as_ref()?;
        let side = self.sides.as_ref()?.expected.as_ref()?;
        let stack = (kind == ElabErrorKind::ResourceLimit).then_some(Limit::Stack);
        let text = crate::matter::reason::in_words(&said);
        let text = text.into();
        let told_before = std::mem::take(&mut self.message);
        LevelTooLarge,
        limit,
        Limit::of(self.0.resource)
        LimitMet(figures)
        match &self.head {
        match refused.parts() {
        match resource {
        match self {
        match self {
        match self {
        matches!(
        matches!(self, Limit::Steps | Limit::Toil | Limit::Bytes)
        matches!(self.message.matter(), Some(Matter::CannotInfer(it))
        matter.fields(&mut |name, datum| {
        matter: impl Into<crate::matter::Matter>,
        Memory,
        message: impl Into<crate::message::Message>,
        message: impl Into<crate::message::Message>,
        MissingCases,
        mut self,
        mut self,
        mut self,
        mut self,
        mut self,
        mut self,
        name: &str,
        name: String,
        NestedRecursion,
        new
        new
        NoModule,
        NoProofFound,
        NotASignature,
        NotExactSplit,
        NotStrictlyPositive,
        NotStructural,
        NotYetSupported,
        NumeralTooLarge,
        old: impl FnOnce() -> crate::message::Message,
        old: impl FnOnce() -> Legend,
        OverlappingClauses,
        Parse,
        parts.map(|part| crate::message::antt_syntax::part(part).into_owned()),
        parts.map(|part| part.print().into_text()),
        places: u32,
        places: Vec<Related>,
        places: Vec<Related>,
        places: Vec<Related>,
        plain.unwrap_or(quoted_plainly),
        print: &std::sync::Arc<antt_text::show::Term>,
        refusal
        refusal.arena = arena;
        ResourceLimit,
        return String::new();
        RewriteIntoPretype,
        RewriteMotiveIllTyped,
        RewriteNeedsPath,
        RewriteNoOccurrence,
        RewriteUndetermined,
        Rows,
        said: crate::matter::reason::Clause,
        said: Vec<crate::matter::reason::Clause>,
        Scope,
        ScrutineeInCase,
        self
        self
        self
        self
        self
        self
        self
        self
        self
        self
        self
        self
        self
        self
        self
        self
        self
        self,
        self.0
        self.0
        self.also.iter_mut().flat_map(|others| &mut others.0)
        self.and_the_others().map(|e| e.span)
        self.arena.checked_sub(1)
        self.at_a_limit() || self.kind == ElabErrorKind::DependsOnUnadmitted
        self.audit();
        self.audit();
        self.audit();
        self.audit();
        self.audit();
        self.blames_the_text() && by.is_some_and(|by| matches!(by.class(), NothingFound | BoundMet))
        self.cut_short = Some(by);
        self.held.as_ref().map_or(&[], |held| &held.places)
        self.held.get_or_insert_default().places = places;
        self.is_a_last_word_on_the_text()
        self.kind = matter.kind();
        self.limit = limit;
        self.limit.is_some()
        self.message = crate::message::Message::of(matter);
        self.message.adding(
        self.message.advise(advice);
        self.message.advise_perhaps(advice);
        self.message.hint_before_the_others(hint);
        self.message.hosts()
        self.message.in_the_call_of(tactic);
        self.places().iter().filter_map(|p| match p {
        self.related = related;
        self.related.iter().find_map(|it| match it {
        self.sides = (expected.is_some() || actual.is_some()).then(|| {
        self.sides.as_ref().is_some_and(|s| s.as_solved)
        self.text.is_empty()
        sentence: NotYet::of(Outstanding::SentenceOfTheKernel, said),
        shown.unwrap_or(quoted_as_shown),
        shows,
        sides: Box<[(String, crate::message::Part); 2]>,
        sides: Option<Box<[(String, crate::message::Part); 2]>>,
        Some(calls.each_ref().map(|call| call.print().into_text()))
        Some(self.and_the_others().find(holds)?.span)
        Some(side.print().into_text())
        Some(side.print().into_text())
        span: Span,
        span: Span,
        span: Span,
        span: Span,
        spelled: &dyn Fn(&crate::message::Part) -> Option<String>,
        spelled: &dyn Fn(&crate::message::Part) -> Option<String>,
        Stack,
        std::iter::once(self).chain(others).collect()
        std::iter::once(self).chain(self.also.iter().flat_map(|others| &others.0))
        Steps,
        TacticRefused,
        term: Option<crate::message::Part>,
        text: crate::message::Parts,
        text: impl Into<crate::message::Parts>,
        Toil,
        told
        told
        true => crate::report::where_they_differ_further_on("types", sides.0, sides.1),
        TypeMismatch,
        UnreachableClause,
        Unsupported,
        use antt_terms::store::Resource;
        use antt_text::show::Node::{self, Cut, Meta, TooLong, Uncopied};
        use antt_text::show::{Item::Known, Node};
        use crate::matter::Class::{BoundMet, NothingFound};
        use crate::matter::Class::{BoundMet, NothingFound};
        use crate::matter::{Matter, cannot_infer::Finding};
        use crate::message::Part;
        waits_for: Vec<String>,
        what: crate::matter::Outstanding,
        Why(clause)
        written: &dyn Fn(&crate::message::Place) -> String,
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
        })
        })
        })
        });
        });
        });
        });
        };
        };
        };
        };
        };
        };
        };
        };
    #[cfg(test)]
    #[cold]
    #[inline(never)]
    #[must_use]
    #[must_use]
    (kind, limit): (antt_terms::ErrorKind, Option<Limit>),
    )
    ) -> ElabError {
    ) -> ElabError {
    ) -> ElabError {
    ) -> ElabError {
    ) -> ElabError {
    ) -> ElabError {
    ) -> ElabError {
    ) -> ElabError {
    ) -> ElabError {
    ) -> ElabError {
    ) -> Legend {
    ) -> Legend {
    ) -> Legend {
    ) -> Option<Span> {
    ) -> Vec<String> {
    ) -> Vec<String> {
    ) -> Vec<String> {
    );
    // (Of the longer texts there may be nothing to say where there is of the quoted ones: a name with a backtick further on. And that they agree as far as they
    // (Two that agree as far as one of them was written out: of those the clause says nothing, and conversion is asked where it refused, as it is of two that
    // ---- refusals of the compiler of matches (spec §6; the findings under `crate::matter` say what each means) ----
    // ---- the `rw` form's refusals (spec §4.13) ----
    // agree as far as they are printed. This is asked of the plain prints: what antt does next must not hang on how a stuck eliminator is displayed.)
    // are printed says no more than it says of the quoted ones; how far that is is not known either: a print in full can stop before its cap.)
    /// "`?0` is the implicit argument {A} of `f` (introduced at 3:9)": a metavariable (or level
    /// "`A` is not in scope here": a variable that a term of the message shows and that the text does not name where the refusal stands, by the
    /// "beneath `(i' : 𝕀)`, on the face `i' = 0` this path constructor, η-expanded, is `pt A`": the binders that every term of the message stands beneath and that no text
    /// "clause 1 of `pred` matches argument 1 with a constructor pattern, but clause 2 has the
    /// "clauses 1 and 2 of `f` both match the case …": a clause of the definition, other than the
    /// "compared part by part, the two types first differ where one has `1` (expected) and the other has `one` (found): the comparison
    /// "computed as far as they go, the two types differ only where one has `q.1 + 0` (expected) and the other has `q.1`
    /// "the `_` at 24:20 was given its value when the text at 24:32–24:35 was checked": a written
    /// "to compute this type further antt would have to unfold `unset`, which does not unfold here": an abstract definition
    /// ([`crate::message::antt_syntax::message_placing`]).
    /// ([`crate::message::Part::MayDo`]). (Before them: `session::unfolding_help` asks whether this error's words begin with a trial run's, and that run's refusal lacks the
    /// ([`crate::message::Part::Notion`]) or a term otherwise ([`crate::message::antt_syntax::message_spelling`]).
    /// ([`crate::report::laid_out`], which says what `around` is). The caller writes the first line between its own words, and the others as they are.
    /// ([`Self::new`] takes any kind), so this panics at one.
    /// (Behind one pointer.)
    /// (ending "(since solved to `ℓ + 1`)" for one solved to a compound level that a late failure
    /// (found)": the one pair of subterms in which the normal forms of the refusal's two sides differ. It
    /// (matches §13)
    /// [`crate::report::abridged`].
    /// [`ElabError::advise`] with advice that may not bear on the refusal ([`crate::message::Message::advise_perhaps`]).
    /// [`ElabError::lines_spelling`] of what was found alone, without the advice ([`crate::message::Message::without_the_advice`], which says what stays). For a front end
    /// [`ElabError::lines`] with each part of the message spelled as `spelled` spells it, and as antt does where that gives `None`. For a front end that writes a place, an
    /// [`ElabError::lines`] with each place that the message names written as `written` writes it, as in [`ElabError::words_placing`].
    /// [`ElabError::of`] IN A CHANGE THAT CONVERTS A PLACE: `old` is the expression that made the message before, kept beside the new one for the length of that change.
    /// [`ElabError::words`] in lines, what to do first, for a front end whose readers may see only the beginning of each line
    /// [`ElabError::words`] of [`crate::message::Message::plain`]: for holding two refusals against each other by what they are about, and for a
    /// [`ElabError::words`] with each place that the message names written as `written` writes it, in place of antt's `3:9`. For a
    /// [`Legend::of`] IN A CHANGE THAT CONVERTS A CLAUSE: `old` is the expression that made the text before ([`ElabError::of_checked`]).
    /// [`Self::about`], of a level metavariable.
    /// [`Self::came_out_of`] sets it.)
    /// [`Self::undetermined`], of a level metavariable.
    /// [`Self::with_sides`] of two types that the message's cap has cut. `further`: the two printed further ([`super::shows::Elab::two_types_further_on`]): the clause in
    /// [`Self::with_sides`] that leaves the message as it is.
    /// [`Sides::as_solved`]; false of an error that has no sides.
    /// [`Sides::unfolded_first`], in antt's syntax.
    /// `beneath`: the binders that the two halves are printed beneath and the refusal's place does not bind, as one writes them after a `λ`; empty
    /// `line:col: Kind: words` ([`Self::words`]), positions 1-based. With no line and column where the error stands at what a host built.
    /// `None` for a message that shows neither (boxed to keep `ElabError`, every `Err` here, small)
    /// `search` found no proof of the goal within its bounds; `cc`'s equations do not join the goal's two sides (spec §4.13)
    /// a `data` declaration is not in the grammar of signatures, or a face of a constructor's boundary not in that of faces (docs/kernel/signatures.md, hits.md)
    /// a `data` declaration's field holds the type being declared inside another type, `node : List T → T`. The occurrence may well be strictly positive: the theory of
    /// a `Def` that the host names, a `DataTy`, a `RecordTy` or a `Type`
    /// a body that was not loaded: the check starts over (`crate::by_need`), unless no step carried it
    /// a case of an `elim` on a named variable uses that variable (spec §4.10, as built: it is
    /// A clause from code that is not converted yet; `what`: which.
    /// a clause stands under an index equation that unification cannot solve (matches §7.9), so the equation the
    /// A clause that names no place: a hint that may not bear on the refusal, and that advises to unfold nothing ([`crate::message::Part::MayDo`]).
    /// A field of the matter that is called `expected` or `actual` is the side of that name ([`ElabError::sides`]), if the error has sides: so two types that were swapped in
    /// a lexical or grammatical error
    /// a limit of the run
    /// a limit or a call's ceiling stopped the task, while this refusal's words were being made, or more was sought to say after it, or the call was at work: the session gave it
    /// a name, fixity or pattern error found by the scope checker
    /// a numeral above the bound (spec §4.5 "numerals") checked against a data type shaped like the
    /// A part of the goal of which a tactic has found no proof, taken apart
    /// a surface form that antt refuses by design; the message names it
    /// a surface form the elaborator does not translate yet; the message names it
    /// a syntax of its own can leave it out or give its own. It may end with an aside on a line of its
    /// a tactic's own refusal of a call (`No::in_words`)
    /// a task's values (`--memory-limit`)
    /// a tuple, in the order in which they were found, and the comparisons that waited and failed, each in its place by the text.
    /// a type that is being declared stands in a field's type where it may not: left of an arrow, above all
    /// a written clause does not hold by computation for the function compiled from the clauses
    /// a written or inferred level beyond the kernel's bound for levels in terms (`Level::INPUT_MAX`; the
    /// a λ into a path type, or a term into a cubical subtype, disagrees with the type's boundary
    /// a λ, tuple, constructor, record literal, system, `hcom` or `elim` where a type cannot be
    /// abstracting the occurrences gives a motive the kernel rejects (a dependent occurrence, an
    /// advised import ([`crate::message::Part::Import`]), the refusal of an import ([`crate::message::Part::ImportRefused`]), a thing of antt's syntax that a sentence names
    /// advises to unfold.)
    /// afterward from what the task had noted, its kind and place or the finished refusal (`session::limit_built`). A block of functions reads the mark: its task says which member failed only as
    /// also the kind of the editor's diagnostic when an analysis could not begin or go on
    /// An argument of the goal around the refusal. The message does not mention it, and it is there only if a host asks ([`crate::session::CheckOptions::parts_of_the_goal`])
    /// an entry taken for an equation is not a homogeneous path (a `PathP` over a real line, `Id`), or the
    /// An error that tells of a bug of antt's own, which antt found without a panic. It is of the kind `Internal`, so that a gate can go
    /// an implicit binder of a declaration that no use can give (spec §4.11)
    /// an implicit or level argument must be written
    /// argument that an equation leaves open; or an equation does not determine where `simp` would stop: the side
    /// as "use a typed `let`". It comes after any advice the error already has.
    /// asked for"). (Where neither type of a mismatch could be written out, it is one that the text mentions, and the refusal MAY
    /// before it stopped, and not as they stood when it began
    /// binds at the refusal's place, as one writes them after a `λ`: a dimension with its type, any other by its name alone. It is no place in the source
    /// both, it also puts [`crate::report::where_they_differ`]'s clause, if any, before the message.
    /// by the kind; its words begin "internal error: " and end by saying whose bug it is. `what`: a clause with no capital and no full
    /// clause states cannot be stated over its pattern variables
    /// Does `change` to those of this refusal and the others that it holds which stand at `at`.
    /// each as the message prints it (the report's `expected` and `actual`; s7 §7.2 has the rule);
    /// end in advice
    /// equal: the first such pair whose comparison a second run could not finish
    /// fault with the text for good ([`Self::is_a_last_word_on_the_text`]), and no check can wait on it (spec §4.5).
    /// for `DependsOnUnadmitted`: the declaration that was not admitted (the report lists it in
    /// for a refusal that a limit raised: the limit. An error of a limit's kind always names it ([`Self::at_a_limit`])
    /// front is made of those, and the message quotes the two as it did.
    /// gives it a name that no `import` could write ([`crate::session::resolver_for`])
    /// go on, with another meaning, tell it anew ([`ElabError::told_anew`]).
    /// governs it, its project file cannot be read, it lies in none of the project's libraries, or its place there
    /// hint on what it unfolded.)
    /// holds a list itself: nothing else puts a refusal into [`Self::also`], and `tools/recursion-audit/allowed.txt` goes by that.
    /// host that made the text from a file of its user's, where line 3 is another line
    /// If this is what a tactic's own code found, and nothing says yet whose call it was: it was `tactic`'s ([`crate::matter::ByATactic::tactic`]). Else nothing.
    /// Implicit ones count, and so do dimensions, faces and their proofs.
    /// in order: `(f a b).x` has two arguments and then a field
    /// incoherent square); the message shows the motive and the kernel's complaint
    /// is antt's, or that of Rust code which a host links into it (a native extension whose module is misnamed; a plug-in that
    /// is made of that, the kind is that finding's, and the host's handle goes with the message. All else stays: the place, the related places, the sides, what the error waits on.
    /// is no place in the source. `sides`: each side's label and its half of the pair, a term. `places`: at how many places the two
    /// It is no place in the source. `sides`: each side's label and its half, a term; `None` where the pair cannot be read.
    /// it opens with, so that the two read as one passage.
    /// it reaches is an instance of the rule's side
    /// it returns an error, so for this one the session finds the member afterward, by the arena that the refusal says, or else by the place
    /// its data show, the case's label among them
    /// its normal form, as a hole's goal has one, if it reads otherwise again
    /// itself, and antt could not tell. Blame and verdicts go by [`Self::limit`] and not by the kind. So an error of a limit's kind that names no limit
    /// kernel's own refusal of one is `KernelRejected(LevelTooLarge)`, the same name)
    /// kernel's refusal of a too-deep value is `KernelRejected(ResourceLimit)`, the same name);
    /// list holds no equation, or an entry that is nothing a list holds
    /// Lists each of `names` under `related` as not in scope ([`Related::NotInScope`]), once, and says nothing in words.
    /// matches on the matter should ask this first. `false` of an error with no matter.
    /// matter is not: a field that is wrong, and shows in the words, fails here. The commit that follows deletes the closures.
    /// may quote whole types. `antt check`, its JSON report and the editor's service show it cut, through
    /// message is then marked.)
    /// metavariable) the message shows, one the solver's reason is about, or the one a refusal
    /// name as a head. It is made of these three alone, so a checked file can keep it and a later run can say it again. (All three are functions of the module's
    /// name that it is shown by. It is no place in the source. A term that shows one does not paste back as it stands. Of a recursion's refusal, also one that only
    /// names as not yet determined. It holds the printed name, what it is in the prose's own words
    /// natural numbers, where it would be written out in constructors
    /// no mismatch's two types, which [`Self::with_sides`] takes. Each side: which it is, and the part by which the sentence shows it. (A side that is no term, as a level is, is not noted: the
    /// no position of the goal as it computes is judgmentally the path's endpoint, or an instance of it; for `grw`, no place that
    /// none if the term is stuck, comes to another form, or takes too many steps
    /// not where a caller spells `error.message` by itself): what the MATTER says beside the words is held to what the ERROR says.
    /// note that quotes a refusal and stays with a declaration that may be saved.
    /// Nothing to say, and so no place named.
    /// nothing, since one of them was written out only so far ([`ElabError::with_sides`]). The
    /// number. Two marks elsewhere do, and neither is handed to [`Self::about`], whose callers have looked theirs up in the table.) (Four bytes
    /// of a refusal at a resource limit inside the comparison of the two: they are shown with what that comparison had solved
    /// Of a refusal of the kernel's that is a limit's sentence and nothing more: what a task that ends early gives (`Globals::in_task_with_cost` and its likes). `None` of any other: a
    /// Of several limits, the one of the lowest rank is the one that a verdict goes by (`session::Unadmitted::rejected`).
    /// of such a refusal: two calls of one definition that the comparison went on to compute because it did not find their arguments
    /// on a face (spec §4.4, §4.8; compared by the elaborator before the kernel sees the term)
    /// one the error is at, that the message names by its number (the whole clause)
    /// out of. In a `mutual` block it says whose the error is. (Kept as the number's
    /// own (`Message::add_aside`), which is lost with the advice; [`crate::message::Message::without_the_advice`] keeps it.
    /// placeholder whose decided value the message shows, and the text whose check decided it
    /// Puts `hint` after what was found and before the hints that stand there already: a hint that may not bear on this error, and that advises to unfold nothing
    /// read off the context, or a hole in such a position
    /// refusal of an admitting call says first where it stood ("in the check of …").
    /// refuses with this kind). (`ClauseNotConfirmed` is not counted: it is a refusal of the
    /// run that asks conversion where it refused is still made, as it is where that clause has nothing to show (`report::says_nothing_of_where_they_differ`).
    /// says nothing of the text: a limit that was met, or a failure of antt's own.
    /// sides have it
    /// signatures has no form for it (docs/kernel/signatures.md R5)
    /// still writes), and the text it was introduced for
    /// stop. Whoever words such an error goes through here (`tests::message::what_blames_antt_is_worded_in_known_places`).
    /// successor, and 0 where it is not known, which takes four bytes: every `Err` here is to stay small. [`Self::made_in`] reads it,
    /// text.)
    /// text: an arena's number counts the arenas of its module, [`crate::ast::Ast::tree`].)
    /// that reads each clause from its text, and one that
    /// that tells of several refusals which advise the same, and says the advice once ([`crate::message::Message::advice`]).
    /// that the refused text waited on, by its kernel name. It is no place in the source. It is what the refusal ASKED FOR:
    /// that, computed as a hole's goal is, if it reads otherwise and was done within the display's steps
    /// The `DependsOnUnadmitted` error about the unadmitted declaration `name`. The words make it through [`super::shows::Elab::rests_on`].
    /// The arena that was in hand when it was raised, by its number ([`crate::ast::Ast::tree`]), where that is known: the innermost that it came
    /// The arena that was in hand when it was raised, by its number, where that is known.
    /// the argument with its head unfolded and the rest computed as a hole's goal is, if that reads otherwise and was done within the display's steps
    /// the argument's place, counted from 0; a constructor's fields alone count
    /// the argument, with what was solved when the declaration ended; words in its place if it is too large to write out
    /// The call that `shown`, a term of this refusal's words, sides or matter, unfolds to ([`crate::session::CheckOptions::heads`]). None is sought for what a tactic or a comparison that
    /// the case's constructor there and must be written so)
    /// The clause `said`, with the places that it names: its English is made here and now. Nothing, if it says nothing.
    /// The clause and its places, apart: for a caller that puts two clauses into one message, or makes the error later.
    /// The clause as data, and its places: for a refusal that is made of a finding. Where messages are audited ([`crate::message::AUDITED`]), the data is held to the text.
    /// The clause by itself: for `Elab::noting_what_has_holes`, for `Elab::and_whose`, which wraps it again, and for a reason that has no two values.
    /// The clauses as data, and the places that they name.
    /// the data, while the sentence reads right, are caught.
    /// the declaration mentions one that was not admitted, or needs what is derived from one
    /// the elaborator broke one of its own invariants
    /// The error of `matter`, found at `span`: its kind and its words are the matter's ([`crate::matter`]).
    /// The error of the finding that `finding` makes around the clause as data; it carries the places that the clause names. (Out of line, for the reason that [`refused`] gives.)
    /// The error's kind is no longer the one that its matter was found under: later code has classed it otherwise (a refusal that is told as antt's own fault, say). Whoever
    /// the file is no module of a library, so nothing of it was elaborated (docs/packaging.md §2.2): no project file
    /// the frame of each function that holds one: `tests::message::an_error_stays_small`.)
    /// the goal is a pretype: a coercion needs a Kan type
    /// the goal still mentions an unsolved metavariable, or neither the goal nor the list settles an
    /// The host's own name for this refusal, if it is a host's and the host gave it one ([`crate::plugin::Refusal::with`], [`crate::message::Message::hosts`]).
    /// the kernel rejected the elaborated term; its own kind says why
    /// The kernel's refusal `e` as an error at `span`.
    /// the machine's memory
    /// The metavariable that the message names as not yet determined (`Elab::undetermined_as_data`); `None` otherwise.
    /// The number of the metavariable, or level metavariable, that the message names as not yet determined; `u32::MAX` where it names none. (No metavariable of a declaration's table has that
    /// the other metavariables shown stand for. `more` is joined by "; " in place of the " — "
    /// the other refusals of the same declaration that were found beside this one: the further wrong fields of a record value or components of
    /// the other said if it fails itself ([`crate::matter::Wording::what_it_found`]). All else of this error is dropped: its place, what it waits on. Where the error itself is to
    /// The others that this refusal holds.
    /// the outermost declared record below the goal itself of which it is a part, computed likewise or else as stated, and how many of `binders` stand around that
    /// The place of this refusal, or of another that it holds, whose words or sides hold that very `print`.
    /// The places of this refusal and of the others that it holds.
    /// the places the message's legend names ([`Related`]); empty for a message without one
    /// The printed names ("?0", "?ℓ1") of the metavariables this clause's places are about.
    /// The refusal of a mention at `span` of the name `name`, which was not admitted, raised in the arena `arena` ([`Self::arena`], as kept): what the elaborator raises where it meets such a
    /// The report lists them after this one ([`Self::with_the_others`]).
    /// The report's spelling (s7 §7.2).
    /// The same of a call's refusal that asks for none: one that its goal, its words or its types name. It is a guess, which no run tries
    /// the session runs the declaration again with it unfolded, and says what came of that (spec §4.14, "What a refusal
    /// the step ceiling of a tactic's call: no option moves it, so the refusal lasts as long as the texts do
    /// the term that was checked against the type
    /// the text is nested deeper than the reader's stack can follow (the parser's refusal; the
    /// The two agree as far as the message quotes them, and the clause in front says where they part further on ([`ElabError::with_sides_that_part_further_on`]), or says
    /// the type that text itself has, each as its message shows it (replacing any it had). Given
    /// the type the error's text is matched or checked against, and the one that text itself has,
    /// The type the error's text is matched or checked against, in antt's syntax.
    /// The type the error's text itself has, gives or was annotated with, in antt's syntax.
    /// the variables that the goal or the search binds around it, outermost first, each with its type, computed as `computed` is or else as stated
    /// The whole name of the item at the head, if it is no universe, and the levels.
    /// the whole name of the item or constructor whose argument it is
    /// This clause and then `more`, with `more`'s places after this one's: a reason, then what
    /// This clause with `places` after its own places.
    /// This clause with `places` for its places.
    /// This error told anew: `finding` is given its message, whole, to hold as a field ([`crate::matter::HeldMessage`]), and what it gives is the error's matter from here on. The message
    /// This error with [`Sides::as_solved`] set so. It does nothing to an error that has no sides.
    /// This error with [`Sides::unfolded_first`] set to `calls`. It does nothing to an error that has no sides.
    /// This error's message, whole, with the kind that it is of, to be a field of ANOTHER error's finding: for a tactic that has asked another for a proof, goes on without one, and quotes what
    /// This error, advising `advice`: an imperative clause with no capital and no full stop, such
    /// This error, marked [`ElabError::cut_short`].
    /// This error, raised by `limit`.
    /// This error, recording that its message names `m` as not yet determined.
    /// This error, which has come out of work in the arena of the number `tree`: marked so, unless it says an inner arena already.
    /// This error, with `expected`, the type its text is matched or checked against, and `actual`,
    /// This error, with the clause on where its two sides first differ as printed before what it found, noted as data ([`crate::matter::Added::WhereTheSidesDiffer`]): for two sides that are
    /// This error, with the places its message's legend names.
    /// This refusal and then the others that it holds, each by itself.
    /// This refusal, with `others` of the same declaration to be listed after it. What the others hold is listed after each, so that none in the list
    /// to be found is a bare variable
    /// variable `n` there": a constructor pattern that a clause the message names by its number
    /// wait on it. So too where the walks over a mismatch's two sides find nothing: it is then what the refusal's own hint
    /// waited shows, for a term that names a `let`, or for more than 16 terms of a declaration.
    /// waits for `one`, which does not unfold here": the judgment at which conversion found a mismatch's two types different.
    /// was not admitted.
    /// What heads a term of the refusal. The message does not mention it, and it is there only if a host asks ([`crate::session::CheckOptions::heads`], [`ElabError::head_of`])
    /// what is to be proved beneath them
    /// What to write instead, in antt's syntax, kept apart from what was found so that a front end with
    /// What was found and then the advice, in antt's syntax and WHOLE. It can be very long: a message
    /// what was found, and what to write instead. Where it advises nothing, what was found may still
    /// where an `Option` takes eight: with `arena`'s four they make up what the `Option` took. Every `Err` here is to stay small, and so is
    /// Where messages are audited ([`crate::message::AUDITED`]) the two must say the same, part for part, but for where one string not yet split ends and the next begins. That is a second source, which the audit of a message against its own
    /// Where messages are audited ([`crate::message::AUDITED`]), wherever an error's words or lines are asked for OF THE ERROR (`words`, `words_placing`, `lines` and its two fellows;
    /// where neither half shows one. `waits_for`: the abstract definitions that the two are stuck on, as the message names them
    /// whether `open` numbers a level metavariable
    /// Whether a checked file can say that it serves this limit's very value alone (`crate::artifact::MadeUnder`; toil goes by the step limit).
    /// Whether a tactic has found nothing, or met a bound of its own, and that is all.
    /// Whether this error finds fault with the text: it does not leave that open ([`Self::could_not_tell`]), and it tells of no failure of antt's own.
    /// Whether this error finds nothing wrong in the text: a limit was met, the run's own or one that a task counts for
    /// Whether this error is of a kind that no text produces, only a bug: the elaborator's `Internal` and the kernel's own. The bug
    /// Whether this error leaves it open whether the text is at fault: a limit was met ([`Self::at_a_limit`]), or the text rests on a declaration that
    /// Whether this error refuses a `where`-bound function whose body leaves something open.
    /// Whether this is the refusal of a tactic that found no proof or met a bound of its own.
    /// Whether this refusal finds fault with the text and ends the declaration. Not so: one of the check
    /// Whether what else is wrong may be told beside this refusal: it finds
    /// would be read as the author's fault. No text makes one: each maker in antt says which limit it met. Rust code that a host links in can
    /// writes at that place
    /// §7.1's `depends_on_unadmitted`); `None` for every other kind
    [
    [one, other]: [(&crate::matter::SideIs, &crate::message::Part); 2],
    ]
    Abstract { definition },
    Abstract { definition: String },
    alike_as_quoted
    alike_as_quoted
    Arena,
    Argument {
    Argument { term, call },
    AtACeiling,
    Beneath { binders },
    Beneath { binders: String },
    Body,
    BoundaryMismatch,
    Box::new(crate::matter::kernel_rejected::Refused {
    ByALimit,
    Bytes,
    CannotInfer,
    Clause { at },
    Clause { at: Span },
    ClauseNotConfirmed,
    compared: &crate::matter::Compared,
    ConstructorArity,
    ConstructorOfWrongType,
    dead_code,
    Decided { placeholder, by },
    Decided { placeholder: Span, by: Span },
    DependsOnUnadmitted,
    enum CutShort {
    enum ElabErrorKind {
    enum Limit {
    Err(refusal())
    ExpectedDataType,
    ExpectedFunctionType,
    ExpectedRecord,
    ExpectedType,
    Field(label),
    Field(String),
    fn apart(self) -> (crate::message::Parts, Held) {
    fn audit(&self) {
    fn from(clause: Legend) -> Why {
    fn from(e: crate::error::SyntaxError) -> ElabError {
    fn from(e: crate::scope::ScopeError) -> ElabError {
    fn from(figures: antt_terms::store::ResourceLimitExceeded) -> LimitMet {
    fn made(
    fn places(&self) -> &[Related] {
    format!(
    format!("beneath `{binders}`, ")
    further: [&crate::message::Part; 2],
    Guessed { definition },
    Guessed { definition: String },
    HeadOf(Box<HeadOf>),
    HeadOf(head),
    held: Option<Box<Held>>,
    Ids,
    if binders.is_empty() {
    ImplicitNotDetermined,
    ImplicitRequired,
    IndexEquationNotSolved,
    Internal,
    Introduced {
    Introduced { name, describe, at },
    KernelRejected(antt_terms::ErrorKind),
    kind, span, message, related, sides, name, open, open_is_a_level, cut_short, limit, also, arena,
    Layout,
    let (shown, plain) = (
    let [quoted_as_shown, quoted_plainly] = quoted;
    let [shown, plain] = further;
    let [shown, plain] = prints.each_ref().map(|[x, y]| {
    let alike_as_quoted = further[1].is_some() && crate::report::shows_nothing(&quoted[1]);
    let alike_as_quoted = plain.is_empty() && prints[1].iter().any(stops);
    let binders = binders.join(" ");
    let binders: Vec<String> = (binders.iter())
    let further = as_shown_and_plainly(further)
    let prints = as_shown_and_plainly([one.1, other.1]);
    let quoted = as_shown_and_plainly(quoted)
    let shows = (said.as_slice().iter())
    let sides = (("expected", expected), ("found", found));
    let stops = |print: &String| print.ends_with(antt_text::show::NOT_REACHED);
    LevelTooLarge,
    match further_on {
    Memory,
    message.begin_as_printed(shown, plain);
    message.begin_as_printed(shown, plain);
    message: &mut crate::message::Message,
    message: &mut crate::message::Message,
    MissingCases,
    NestedRecursion,
    NoModule,
    NoProofFound,
    NotASignature,
    NotExactSplit,
    NotInScope { name },
    NotInScope { name: String },
    NotStrictlyPositive,
    NotStructural,
    NotYetSupported,
    NumeralTooLarge,
    old.expect_err("it makes a refusal").message
    OverlappingClauses,
    Parse,
    PartLeft(Box<PartLeft>),
    PartLeft(part),
    PartOfTheGoal(Box<PartOfTheGoal>),
    PartOfTheGoal(part),
    Pattern { at },
    Pattern { at: Span },
    places.push(Related::Beneath {
    places: Vec<Related>,
    pub actual: Option<crate::message::Part>,
    pub alike_as_quoted: bool,
    pub as_solved: bool,
    pub at: Span,
    pub binders: Vec<(String, crate::message::Part)>,
    pub call: Option<Call>,
    pub computed: Option<crate::message::Part>,
    pub computed: Option<crate::message::Part>,
    pub expected: Option<crate::message::Part>,
    pub fn about(mut self, m: antt_terms::syntax::MetaId) -> ElabError {
    pub fn actual(&self) -> Option<String> {
    pub fn advice(&self) -> Option<String> {
    pub fn advise(mut self, advice: impl Into<crate::message::Parts>) -> ElabError {
    pub fn advise_perhaps(mut self, advice: impl Into<crate::message::Parts>) -> ElabError {
    pub fn at_a_limit(&self) -> bool {
    pub fn blames_antt(&self) -> bool {
    pub fn depends_on(
    pub fn expected(&self) -> Option<String> {
    pub fn figures(self) -> antt_terms::store::ResourceLimitExceeded {
    pub fn head_of(&self, shown: &antt_text::show::Term) -> Option<&Call> {
    pub fn held(self) -> crate::matter::HeldMessage {
    pub fn hosts(&self) -> Option<crate::span::Handle> {
    pub fn internal(span: Span, what: impl std::fmt::Display) -> ElabError {
    pub fn into_parts(self) -> (crate::message::Parts, Vec<Related>) {
    pub fn is_empty(&self) -> bool {
    pub fn item(&self) -> (Option<&str>, &[antt_text::show::Level]) {
    pub fn limit(self) -> Limit {
    pub fn limited_by(mut self, limit: Option<Limit>) -> ElabError {
    pub fn lines(&self, around: usize) -> Vec<String> {
    pub fn lines_of_what_was_found(
    pub fn lines_placing(
    pub fn lines_spelling(
    pub fn may_do(hint: String) -> Legend {
    pub fn name(&self) -> String {
    pub fn name(self) -> &'static str {
    pub fn names(&self) -> impl Iterator<Item = &str> {
    pub fn new(
    pub fn of(refused: &antt_terms::Error) -> Option<LimitMet> {
    pub fn of(resource: antt_terms::store::Resource) -> Limit {
    pub fn of(span: Span, matter: impl Into<crate::matter::Matter>) -> ElabError {
    pub fn of_kernel(e: &antt_text::refusal::Refusal, span: Span) -> ElabError {
    pub fn reclassed(&self) -> bool {
    pub fn render(&self, src: &str) -> String {
    pub fn sides_are_as_solved(&self) -> bool {
    pub fn then(mut self, more: Legend) -> Legend {
    pub fn told_anew<M: Into<crate::matter::Matter>>(
    pub fn undetermined(&self) -> Option<antt_terms::syntax::MetaId> {
    pub fn unfolded_first(&self) -> Option<[String; 2]> {
    pub fn with_related(mut self, related: Vec<Related>) -> ElabError {
    pub fn with_sides(
    pub fn words(&self) -> std::borrow::Cow<'_, str> {
    pub fn words_placing(&self, written: &dyn Fn(&crate::message::Place) -> String) -> String {
    pub head: antt_text::show::Node,
    pub kind: ElabErrorKind,
    pub limit: Option<Limit>,
    pub message: crate::message::Message,
    pub name: Option<Box<str>>,
    pub normal: Option<crate::message::Part>,
    pub of: String,
    pub place: u32,
    pub related: Vec<Related>,
    pub shown: std::sync::Arc<antt_text::show::Term>,
    pub sides: Option<Box<Sides>>,
    pub span: Span,
    pub stated: crate::message::Part,
    pub stated: crate::message::Part,
    pub then: Vec<Then>,
    pub unfolded_first: Option<[crate::message::Part; 2]>,
    pub within: Option<(u32, crate::message::Part)>,
    pub(crate) also: Option<Box<Others>>,
    pub(crate) arena: u32,
    pub(crate) cut_short: Option<CutShort>,
    pub(crate) fn a_tactic_found_no_proof(&self) -> bool {
    pub(crate) fn about_a_level(mut self, p: antt_terms::level::LevelParam) -> ElabError {
    pub(crate) fn and_also(mut self, others: impl IntoIterator<Item = ElabError>) -> ElabError {
    pub(crate) fn and_the_others(&self) -> impl Iterator<Item = &ElabError> {
    pub(crate) fn beginning_with_where_they_differ(
    pub(crate) fn blames_the_text(&self) -> bool {
    pub(crate) fn came_out_of(mut self, tree: u32) -> ElabError {
    pub(crate) fn can_be_gone_past(&self) -> bool {
    pub(crate) fn could_not_tell(&self) -> bool {
    pub(crate) fn cut_short(mut self, by: CutShort) -> ElabError {
    pub(crate) fn each_at(&mut self, at: Span, change: &mut dyn FnMut(&mut ElabError)) {
    pub(crate) fn finds<F: Into<crate::matter::Matter>>(
    pub(crate) fn hint(&mut self, hint: String) {
    pub(crate) fn in_the_call_of(&mut self, tactic: impl FnOnce() -> crate::matter::NamedItem) {
    pub(crate) fn into_its_clauses(self) -> (crate::matter::reason::Reason, Vec<Related>) {
    pub(crate) fn into_reason(self) -> (crate::matter::reason::Reason, Vec<Related>) {
    pub(crate) fn is_a_last_word_on_the_text(&self) -> bool {
    pub(crate) fn is_a_tactics_plain_no(&self) -> bool {
    pub(crate) fn is_of_a_blank_in_a_where_block(&self) -> bool {
    pub(crate) fn is_stated_in_a_file(self) -> bool {
    pub(crate) fn lists_as_not_in_scope(&mut self, names: impl IntoIterator<Item = String>) {
    pub(crate) fn made_in(&self) -> Option<u32> {
    pub(crate) fn of_a_name_that_was_not_admitted(span: Span, name: &str, arena: u32) -> ElabError {
    pub(crate) fn of_checked(
    pub(crate) fn place_that_holds(
    pub(crate) fn places(&self) -> impl Iterator<Item = Span> {
    pub(crate) fn plain_words(&self) -> String {
    pub(crate) fn rank(self) -> u8 {
    pub(crate) fn the_others(&mut self) -> impl Iterator<Item = &mut ElabError> {
    pub(crate) fn undetermined_level(&self) -> Option<antt_terms::level::LevelParam> {
    pub(crate) fn with_sides_as_data(
    pub(crate) fn with_sides_as_solved(mut self, as_solved: bool) -> ElabError {
    pub(crate) fn with_sides_that_part_further_on(
    pub(crate) fn with_the_calls_unfolded_first(
    pub(crate) fn with_the_others(mut self) -> Vec<ElabError> {
    pub(crate) open: u32,
    pub(crate) open_is_a_level: bool,
    pub(super) fn also_naming(mut self, places: Vec<Related>) -> Legend {
    pub(super) fn clause(self) -> Legend {
    pub(super) fn naming(mut self, places: Vec<Related>) -> Legend {
    pub(super) fn new(
    pub(super) fn of(said: crate::matter::reason::Clause, places: Vec<Related>) -> Legend {
    pub(super) fn of_checked(
    quoted: [&crate::message::Part; 2],
    reason = "no place that refuses by `self.err(…)` is being converted just now: the next change that converts one calls this, and takes this line out"
    RefusedAt {
    RefusedAt { sides, beneath, waits_for },
    ResourceLimit,
    RewriteIntoPretype,
    RewriteMotiveIllTyped,
    RewriteNeedsPath,
    RewriteNoOccurrence,
    RewriteUndetermined,
    Rows,
    said: crate::message::Parts,
    said: Vec<crate::matter::reason::Clause>,
    Scope,
    ScrutineeInCase,
    Stack,
    Steps,
    TacticRefused,
    text: crate::message::Parts,
    Toil,
    TypeMismatch,
    Unlike {
    Unlike { sides, places },
    UnreachableClause,
    Unsupported,
    use crate::matter::{NotYet, Outstanding, ShownTerm};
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
    })
    });
    });
    },
    },
    },
    },
#[cold]
#[derive(Clone)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Default)]
#[derive(Clone, Default)]
#[derive(Clone, PartialEq, Eq, Debug)]
#[derive(Clone, PartialEq, Eq, Debug)]
#[derive(Clone, PartialEq, Eq, Debug)]
#[derive(Clone, PartialEq, Eq, Debug, Default)]
#[expect(
#[inline(never)]
#[must_use]
#[must_use]
) -> bool {
) -> bool {
) -> Box<crate::matter::kernel_rejected::Refused> {
);
);
);
)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! a message, which says what was found and, apart from it, any advice. A kernel rejection of an
//! elaborated term keeps the kernel's kind.
//! Elaboration errors (spec §7.2): a closed set of kinds, each with the span it is reported at,
///
///
/// "beneath `n (i : 𝕀)`, ", for a refusal all of whose terms stand beneath `binders`, which no text binds at its place: each by its name, and whether it is a dimension. And
/// ([`Sides::alike_as_quoted`]).
/// (docs/elaborator/messages-as-data.md, section 6, step 3).
/// [`begin_with_where_the_sides_differ`] of two types, `quoted`, that the message's cap has cut; `further`: the two printed further ([`ElabError::with_sides_that_part_further_on`]). The
/// [`crate::report::where_they_differ`] of a mismatch's two types; `further_on`: [`crate::report::where_they_differ_further_on`].
/// [`ElabError::also`]'s list. (A type of its own, so that it can stand in a box, which keeps `ElabError`, every `Err` here, small.)
/// [`ElabError::beginning_with_where_they_differ`]). It is made of the two alone, so it can be made again ([`crate::matter::Added::WhereTheSidesDiffer`]); and it is made twice: of the two
/// `related` (docs/elaborator/s7 §7.2), for a program that reads the report and should not have to
/// A clause a refusal's message quotes, with the places it names as data: what each `?N` the
/// A head, with what is applied to it and taken from it.
/// A limit that a task met, with the kernel's figures (`antt_terms::store::ResourceLimitExceeded`): which limit it was, what it stood at, and what the task had taken by then. The limit's own
/// A part of a call's goal that has no proof.
/// A place in the source that a message names in prose, given as data too: the report's
/// A step of [`Call::then`].
/// A term that a refusal shows, and the call that it unfolds to.
/// alone it could quote a raw `elim` that its reader sees nowhere. Whether the two are alike as far as they are quoted ([`Sides::alike_as_quoted`]).
/// An argument of the type against which a term around the refusal was checked, or an argument within one.
/// as the sentence shows them, in which a stuck eliminator may be shown as the call that left it, and of the plain prints, which is what the message reads plainly. Made of the plain prints
/// at once ([`Legend::of`]); a clause from code that is not converted yet is held as its parts, under a tag ([`Legend::new`]).
/// Beside the text it holds the same as data ([`crate::matter::reason::Clause`]), for a refusal that is built as a [`crate::matter::Matter`] ([`Legend::into_reason`]). The text is made of the data
/// clause is made of those four values alone, so [`crate::matter::Added::WhereTheSidesDifferFurtherOn`] can make it again. Returns whether the two are alike as far as they are quoted
/// does not compute, and may be all that keeps the two apart, and then the refusal says so. So whoever turns this reason into an error has to name the two
/// former for what it has not named ([`Legend::then`]). The text comes out only
/// inside the error it belongs to ([`Legend::finds`]) or together with the places.
/// It has no way of its own into an error. The refusal is made by `Elab::noting_what_has_holes`, which is handed the two values too: an earlier declaration with a hole
/// message shows stands for and where a written `_` it shows got its value (`Elab::whose`), the
/// nothing wrong in the text: antt could not tell (which verdict each gives: `session::Verdict`).
/// parse a sentence for a position.
/// Puts [`crate::report::where_they_differ`]'s clause on a refusal's two sides, if it has any, before what `message` found ([`ElabError::with_sides`],
/// report and the fixtures use.
/// sentence is made of these alone (`antt_text::words::in_words`), so whoever holds one can say the sentence, and a caller can read the figures.
/// solver's reason for answering "different" (`Elab::because`), or the reason and then the
/// The error kinds of spec §7.2 that the built slices can raise. `name()` is the spelling the
/// The kernel's refusal of the kind `kind`, which says `said`, as a datum.
/// The refusal that `refusal` makes, made OUT OF LINE. A finding is built by value, at the size of the largest variant of its home, and so are the words' temporaries: inlined, they
/// the same as data, added to `places` ([`Related::Beneath`]). Nothing for no binder.
/// The two types a mismatch's message shows ([`ElabError::sides`]).
/// The words of [`ElabError::internal`], for a refusal that is not yet an `ElabError`.
/// Two parts of a message as it shows them when it is spelled, and as they read plainly ([`crate::message::Part::plain`]).
/// values. `Why::clause` is the one way round, for a reason that has none. (A comparison whose reason is never asked for is not held to this: a plain test by conversion, say.)
/// What a [`Legend`] holds beside its text: the places that it names, and the clauses as data.
/// What stopped the task ([`ElabError::cut_short`]).
/// What the refusal `old` says: for the closure of [`ElabError::of_checked`] at a place that was `return self.err(…)`, so that the old expression stays as it was
/// Which limit raised a refusal: the kernel's `store::Resource` without its figures. A refusal at any of them finds
/// Why a comparison of two values failed: the solver's reason, and then what each `?N` that the refusal shows stands for (`Elab::because_and_whose`).
/// would lie in the frame of the function that refuses.
crate::wire!(
crate::wire!(
crate::wire!(
crate::wire!(enum Related {
crate::wire!(enum Then {
crate::wire!(struct Call { head, then });
crate::wire!(struct ElabError {
crate::wire!(struct HeadOf { shown, call });
crate::wire!(struct LimitMet(figures));
crate::wire!(struct Others(errors));
crate::wire!(struct PartLeft { binders, stated, computed, normal, within });
crate::wire!(struct PartOfTheGoal { of, place, at, stated, computed });
crate::wire!(struct Sides { expected, actual, as_solved, unfolded_first, alike_as_quoted });
fn as_shown_and_plainly(parts: [&crate::message::Part; 2]) -> [[String; 2]; 2] {
fn where_the_types_differ(expected: &str, found: &str, further_on: bool) -> String {
impl Call {
impl ElabError {
impl ElabErrorKind {
impl From<antt_terms::store::ResourceLimitExceeded> for LimitMet {
impl From<crate::error::SyntaxError> for ElabError {
impl From<crate::scope::ScopeError> for ElabError {
impl From<Legend> for Why {
impl Legend {
impl Limit {
impl LimitMet {
impl Why {
pub enum ElabErrorKind {
pub enum Limit {
pub enum Related {
pub enum Then {
pub struct Call {
pub struct ElabError {
pub struct HeadOf {
pub struct Legend {
pub struct LimitMet(antt_terms::store::ResourceLimitExceeded);
pub struct PartLeft {
pub struct PartOfTheGoal {
pub struct Sides {
pub struct Why(Legend);
pub type EResult<T> = Result<T, ElabError>;
pub(crate) enum CutShort {
pub(crate) fn begin_with_where_the_sides_differ(
pub(crate) fn begin_with_where_the_sides_differ_further_on(
pub(crate) fn beneath_unwritten(binders: &[(String, bool)], places: &mut Vec<Related>) -> String {
pub(crate) fn blaming_antt(what: impl std::fmt::Display) -> String {
pub(crate) fn refused<T>(refusal: impl FnOnce() -> ElabError) -> EResult<T> {
pub(crate) fn refused_by_the_kernel(
pub(crate) fn said(old: EResult<()>) -> crate::message::Message {
pub(crate) struct Others(Vec<ElabError>);
struct Held {
use crate::span::{LineMap, Span};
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
}
}
}
}
}
}
});
});
});
