


























































































































































































































































































































                                    binder.instance,
                                    format_args!("{} = {}", binder.spelled(), part.text),
                                )),
                                None => text.push_str(&bracketed(part, Shape::Whole)),
                                Some(binder) => text.push_str(&crate::names::brackets(
                            .collect();
                            .map(|p| bracketed(p, Shape::Prefix))
                            _ => &[],
                            match part.implicit {
                            matches::SkeletonHolds::Record { labels } => labels,
                            text.push(' ');
                            }
                        $($($crate::matter::Datum::spell_the_imports($field, scope);)+)?
                        $($(each(stringify!($field), $field);)+)?
                        (0, _) => "`",
                        (_, 1) => " or `",
                        (text, Shape::Prefix)
                        .list(definitions, ", ", |to, it| _ = to.words("`").name(it).words("`"));
                        .list(hypotheses, ", ", |to, it| _ = to.words("`").quoted(it).words("`"))
                        .list(line, " ", |to, it| _ = to.name(it))
                        .map(|term| crate::message::antt_syntax::part(&term.part()).into_owned());
                        .words(" (if the goal needs one, list it with its arguments)");
                        .words("` under the signature, as its one such line: a trial run with it got past this refusal; ");
                        1 => " stands by its signature alone, since it or its `mutual` block has holes, and does not compute: this refusal may go when they are filled; ",
                        1 if *refused => " stands by its signature alone, since it was refused or left something undetermined, and does not compute: this refusal may go when that is mended; ",
                        _ => " stand by their signatures alone, since they or their `mutual` blocks have holes, and do not compute: this refusal may go when they are filled; ",
                        _ => ", `",
                        _ if *refused => " stand by their signatures alone, since they have holes, were refused or left something undetermined, and do not compute: this refusal may go when that is mended; ",
                        continue;
                        crate::report::the_one_pair(compared.words(), sides.0, sides.1, *places)
                        crate::report::the_two_whole(compared.words(), sides.0, sides.1)
                        for part in &self.parts {
                        head: None,
                        implicit,
                        in_operator_form(head.spelled(), &holes)
                        left: place.holds.parts(),
                        let _ = &each;
                        let _ = scope;
                        let holes: Vec<String> = (self.parts.iter())
                        let mut text = head.spelled().to_string();
                        None => to.words("a limit of its own; call it alone to see which"),
                        parts: Vec::new(),
                        Some(it) => it.word(to.words("its own limit of "), (called, *too_deep), None),
                        to.words(" and ").number(more.len() as u64).words(" more");
                        tuple: Some(match &place.holds {
                        }
                        }),
                    "\ncomputed, the type that was searched reads `{text}`"
                    "write out the record or tuple left blank in `{}`: some of its fields stay open, so the entry is a lemma about all their values, not one fact; ",
                    $($name::$variant $({ $($field),+ })? => {
                    $($name::$variant $({ $($field),+ })? => {
                    $($name::$variant { .. } => $code,)+
                    $($name::$variant { .. } => $code,)+
                    $($name::$variant { .. } => $code,)+
                    $($name::$variant { .. } => $crate::elab::error::ElabErrorKind::$kind($crate::shaped!(@kernels self, $kernels)),)+
                    $($name::$variant { .. } => $crate::matter::Class::$class,)+
                    $($name::$variant { .. } => $crate::matter::KindOfATactics::$kind.kind(),)+
                    $($name::$variant { .. } => stringify!($variant),)+
                    $(Matter::$kind(finding) => &**finding,)+
                    $(Matter::$kind(finding) => finding.spell_the_imports(scope),)+
                    $(Matter::$kind(finding) => Matter::$kind(finding.clone()),)+
                    &text(set),
                    (_, true) => "`, write that and add ",
                    (one.is.words(), &x),
                    (other.is.words(), &y),
                    (true, _) => "`, take the name off this line and add ",
                    *and_more,
                    .filter(|(_, part)| part.text != "_")
                    .flatten();
                    .map(|(label, part)| (label.spelled().to_string(), part.text));
                    .map(|side| crate::message::antt_syntax::part(&side.term.part()).into_owned());
                    .then(|| {
                    [&expected.part(), &actual.part()],
                    [&expected_further.part(), &actual_further.part()],
                    [(&one.is, &one.term.part()), (&other.is, &other.term.part())],
                    [side] => format!("one side ({}) is", side.is.words()),
                    _ => "`, add ",
                    _ => format!("both {} are", compared.words()),
                    _ if sides.len() < terms.len() => "long terms are".to_string(),
                    any
                    compared,
                    compared.words(),
                    constructor: con,
                    entry.text().unwrap_or("…")
                    false => message.prepend(crate::message::Part::ToDo(line + "; ")),
                    head: Some((con, *operator)),
                    if !more.is_empty() {
                    if stated == computed {
                    implicit,
                    left: *parts,
                    let (named, more) = definitions.split_at(definitions.len().min(3));
                    let [stated, computed] = [stated, computed]
                    let before = match (k, lines.len() - k) {
                    let found = Box::new(<$finding as crate::wire::Wire>::take(from)?);
                    let line = format!(" — computed, `{stated}` reads `{computed}`");
                    let mut any = false;
                    let plain = crate::message::antt_syntax::parts(&plain);
                    let plain: Vec<_> = said.as_slice().iter().map(|part| part.plain()).collect();
                    match count {
                    Matter::ByATactic(by) => by.finding(),
                    Matter::ByATactic(by) => by.found.spell_the_imports(scope),
                    Matter::ByATactic(by) => Matter::ByATactic(by.clone()),
                    members,
                    message,
                    message,
                    message.append(crate::message::Part::AsPrinted(line.clone()));
                    message.append(part);
                    message.reads_plainly(line, String::new());
                    None => return done.text,
                    None => {
                    open.push(Open {
                    operator,
                    parts,
                    parts: Vec::new(),
                    return ::std::option::Option::Some($name::$variant $({ $($field: $crate::matter::field(fields, stringify!($field), by)?),+ })?);
                    return by.other(part);
                    return message.add_to_the_plain_reading(first, &plain);
                    return Some(ByATactic { tactic, found });
                    self.advice.push(crate::message::then());
                    shaped.fields(&mut |_, field| any = any || holds_one(field, left));
                    Some(above) => above.parts.push(done),
                    Some(text) => (text, Shape::Operator),
                    to.list(named, ", ", |to, it| _ = to.words("`").name(it).words("`"));
                    to.words("\nalso tried: `").name(called).words("` stopped at ");
                    to.words("\nthe first search took no instance of ")
                    to.words("\nthese don't unfold here, and an `unfolding` line may name them: ")
                    to.words("write the line `unfolding ")
                    to.words(before).import(line).words("`");
                    to.words(match definitions.len() {
                    Told::TheOnePair { places } => {
                    Told::Whole | Told::ByTheSentence => {
                    top.parts.push(whole(name(at - 1).unwrap_or("_")));
                    top.parts.push(whole(name.spelled()));
                    true => message.add_aside(&format!("(this may not bear on the refusal: {line})")),
                    tuple: None,
                    }
                    }
                    }
                    }
                    }
                    })
                    })
                    })+
                    })+
                    });
                    };
                    };
                "\n`search` did not guess a function here, since others read this term or the goal may hold data: if the proof needs one, state the law as a lemma of its own, or apply it by hand".into(),
                "\nthis call's `steps n` is below the default, so it left out its last tries: take `steps` off to have them made".into(),
                "\nthis tactic doesn't see an argument bound as `_`. If it's a hypothesis that the goal needs, name it".into(),
                "`{}` is a constructor, so a variable wants another name",
                "`⦃{0}⦄` of `{1}` was looked up: to take what the types say, write `⦃{0} = _⦄`",
                "if the two ends are paths `p` and `q` from `a` to `b`, this constructor is a square: write its extension type, `(k i : 𝕀) → {} … [ k = 0 ↦ p i | k = 1 ↦ q i | i = 0 ↦ a | i = 1 ↦ b ]`, with each face written out, and the point itself for `refl`",
                $(#[doc = $vdoc:literal])+
                $(#[doc = $vdoc:literal])+
                $(#[doc = $vdoc:literal])+
                $(#[doc = $vdoc:literal])+
                $(#[doc = $vdoc])+
                $(#[doc = $vdoc])+
                $(#[doc = $vdoc])+
                $(#[doc = $vdoc])+
                $($crate::matter::Datum::spell_the_imports(&mut self.$field, scope);)+
                $(($code, stringify!($variant), &[$($((stringify!($field), stringify!($ty))),+)?])),+
                $(($code, stringify!($variant), &[$($((stringify!($field), stringify!($ty))),+)?])),+
                $(($code, stringify!($variant), &[$($((stringify!($field), stringify!($ty))),+)?])),+
                $(each(stringify!($field), &self.$field);)+
                $(if form == stringify!($variant) {
                $crate::elab::error::ElabErrorKind::$kind
                $crate::matter::Data::Shaped(self)
                $crate::matter::Data::Shaped(self)
                $crate::matter::Datum::data(&self.0)
                $crate::matter::Datum::of_part(part, by).map($name).or_else(|| by.other(part))
                $crate::matter::Datum::spell_the_imports(&mut self.0, scope)
                $crate::matter::Matter::$kind(Box::new(finding))
                $crate::matter::Matter::$kind(Box::new(finding))
                $crate::wire::Wire::put(&name, to)?;
                $crate::wire::Wire::put(self, to)
                $variant $({ $($(#[$fmeta])* $field: $ty),+ })?
                $variant $({ $($(#[$fmeta])* $field: $ty),+ })?
                $variant $({ $($(#[$fmeta])* $field: $ty),+ })?
                $variant $({ $($(#[$fmeta])* $field: $ty),+ })?
                $variant:ident $({ $($(#[$fmeta:meta])* $field:ident : $ty:ty),+ $(,)? })?
                $variant:ident = $code:literal $({ $($(#[$fmeta:meta])* $field:ident : $ty:ty),+ $(,)? })?
                $variant:ident = $code:literal in $kind:ident, $class:ident $({ $($(#[$fmeta:meta])* $field:ident : $ty:ty),+ $(,)? })?
                $variant:ident = $code:literal of $kernels:ident $({ $($(#[$fmeta:meta])* $field:ident : $ty:ty),+ $(,)? })?
                (crate::names::record_pattern(parts, rest), Shape::Whole)
                (format!("({})", parts.join(" , ")), Shape::Whole)
                (other as &dyn ::std::any::Any).downcast_ref::<$name>() == ::std::option::Option::Some(self)
                )));
                ));
                ));
                ));
                );
                );
                -i128::from(*n)
                .as_deref()
                .filter(|both| before_a_dot(*both)))
                .is_some_and(|rest| rest.starts_with('.') && !module.is_empty())
                .zip(module)
                // (a blank is left to `..`: the record can be wide, and the field private)
                // (after the clause on where the two differ as printed, if the message begins with one, even one since emptied; else in front)
                // (the cache does not record whether a body has a hole or was refused, so a note that quotes the refusal leaves this out)
                /// What is found. Nothing of this kind is converted yet.
                ::std::boxed::Box::new(::std::clone::Clone::clone(self))
                ::std::option::Option::None
                ::std::option::Option::Some($name { $($field: $crate::matter::field(fields, stringify!($field), by)?),+ })
                _ => false,
                _ if implicit.is_some() && place.may_be_left_out() => {}
                actual,
                actual_further,
                and_more,
                begin_with_where_the_values_differ(message, &found.part(), &required.part());
                binder.spelled(),
                case,
                compared,
                compared,
                compared,
                continue;
                Data::Held(_) => true,
                Data::Many(items) => items.into_iter().any(|item| holds_one(item, left)),
                Data::Shaped(shaped) => {
                declared.spelled()
                definitions,
                expected,
                expected_further,
                false
                for (k, line) in lines.iter().enumerate() {
                for part in to.done().0 {
                for ShownComputed { stated, computed } in terms {
                form: Shape::Whole,
                Former::Hcom | Former::Com => "the earlier tube",
                Former::Hcom | Former::Com => "this tube",
                Former::PartialElement => "the earlier part",
                Former::PartialElement => "this part",
                Former::System | Former::Subtype | Former::ExtensionType => "the earlier face",
                Former::System | Former::Subtype | Former::ExtensionType => "this face",
                head.spelled()
                hint: Wording::in_one_string(says),
                hint: Wording::in_one_string(says),
                i128::from(*n)
                if *name == *std::any::type_name::<$finding>() {
                if let Told::ByTheSentence = told {
                if std::mem::take(&mut self.joins_what_is_held) {
                implicit,
                let $crate::matter::Part::Row(fields) = part else {
                let (form, fields) = $crate::matter::form_of(part)?;
                let (x, y) = (one.term.part(), other.term.part());
                let [x, y] = [one, other]
                let _ = (&fields, &by);
                let _ = crate::elab::error::begin_with_where_the_sides_differ(
                let _ = crate::elab::error::begin_with_where_the_sides_differ_further_on(
                let at = at.as_ref().map_or(String::new(), |it| format!(" at {}", place(it)));
                let done = open.pop().expect("it was looked at").closed();
                let edit = edit.as_ref().map_or(String::new(), |it| format!(": {}", said(it)));
                let first = first.as_deref().unwrap_or_default();
                let first = message.begins_as_printed();
                let gave_way = |side: &&Side| terms.iter().any(|it| it.computed == side.term);
                let in_the_holes = (operator && self.parts.iter().all(|p| p.implicit.is_none()))
                let line = "\nlong terms are shown computed here, as a hole's goal is";
                let line = format!("write {}{at}, which no tactic chooses{edit}", said(what));
                let line = Wording::in_one_string(|to| {
                let line = Wording::in_one_string(|to| {
                let members = members.iter().map(text).collect();
                let mut to = Wording::default();
                let mut to = Wording::default();
                let name = ::std::string::String::from(::std::any::type_name::<$name>());
                let part = computed.part();
                let parts = (labels.iter().zip(self.parts))
                let parts: Vec<&str> = self.parts.iter().map(|p| &*p.text).collect();
                let place = |it: &crate::message::Place| crate::message::antt_syntax::part(&(*it).into()).into_owned();
                let rest = self.parts.iter().any(|part| part.text == "_");
                let said = match told {
                let said = |it: &NotYet| crate::message::antt_syntax::parts(it.parts.as_slice());
                let sides = ((one.is.words(), &x), (other.is.words(), &y));
                let sides: Vec<_> = [one, other].into_iter().filter(gave_way).collect();
                let text = crate::message::antt_syntax::part(&part);
                let text = |quoted: &Quoted| quoted.text().unwrap_or("…").to_string();
                let unfolded: Vec<&str> = unfolded.iter().filter_map(NamedItem::whole).collect();
                let which = match sides[..] {
                lines,
                match *self {}
                match *self {}
                match *self {}
                match *self {}
                match *self {}
                match *self {}
                match behind {
                match in_the_holes {
                match open.last_mut() {
                match self {
                match self {
                match self {
                match self {
                match self {
                match self {
                match self {
                match self {
                match self {
                match self {
                match self {
                match self {
                matches::SkeletonHolds::Con {
                matches::SkeletonHolds::Tuple { .. } | matches::SkeletonHolds::Record { .. } => {
                matches::SkeletonHolds::Variable { name: None }
                matches::SkeletonHolds::Variable { name: Some(name) }
                members,
                message.a_trial_bore_the_hint_out(&unfolded);
                message.add_a_line(format!(
                message.add_a_line(format!("\n({})", crate::report::to_paste(lines)));
                message.add_a_line(line.to_string());
                message.add_a_line(Wording::in_one_string(|to| {
                message.add_a_line(Wording::in_one_string(|to| {
                message.add_a_line(Wording::in_one_string(|to| {
                message.add_a_remark(format!(" — {which} shown computed, as a hole's goal is"));
                message.add_aside(&a_motive_binds_the_indices_first(*indices));
                message.add_aside(&the_goal_names_what_is_matched_on(matched.spelled()));
                message.add_computed(first, said);
                message.advise_first(to.done().0);
                message.append(crate::elab::what_the_set_stands_for(
                message.append(Wording::in_one_string(|to| note.word(to)));
                message.begin_otherwise_as_printed(crate::report::where_they_differ(
                message.lead_with(a_long_side(is.words(), computed));
                message.prepend(crate::message::Part::ToDo(format!(
                message.prepend(crate::message::Part::ToDo(line));
                message.prepend(crate::message::Part::ToDo(line.clone()));
                message.reads_plainly(line, String::new());
                name,
                name.spelled()
                None => ("_".to_string(), Shape::Whole),
                on_a_line,
                on_natives: false,
                on_natives: true,
                on_unfolding,
                on_unfolding: true,
                one,
                one,
                one,
                other,
                other,
                other,
                pub enum Finding in $kind {}
                refused,
                respelled,
                return false;
                return true;
                self.advice.push(crate::message::then());
                self.advice.push(part);
                self.perhaps = message.advice_may_not_bear();
                self.words(between);
                set,
                shaped! {
                show_computed(message, terms);
                show_computed(message, terms);
                Some(only) => (only.text, only.form),
                Some(ShownTerm::Clipped(term.clone(), *most))
                Some(ShownTerm::NotWritten(NotWritten::APretype))
                Some(ShownTerm::NotWritten(NotWritten::ItsVariablesAreGone))
                Some(ShownTerm::NotWritten(NotWritten::TooManySteps))
                stringify!($name)
                terms,
                text: text.to_string(),
                to.clause(said);
                to.words("if you mean a library's `").name(name);
                to.words(match (on_a_line, respelled) {
                told,
                unfolds: unfolds.iter().map(whole).collect(),
                unfolds: Vec::new(),
                unnamed_parts,
                why: WhyDropped::NothingStandsBetween | WhyDropped::ATrialPassed,
                | matches::SkeletonHolds::Decided { .. } => {
                | matches::SkeletonHolds::Dimension { name: None }
                | matches::SkeletonHolds::Dimension { name: Some(name) } => {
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
                } => open.push(Open {
                }));
                }));
                }));
                })+
                }),
                });
                });
                });
                };
                };
                };
            "a part that stands by itself was said inside a string"
            #[allow(dead_code)]
            #[inline(never)]
            $(
            $(
            $(
            $(
            $(
            $(
            $(
            $(
            $($(#[$fmeta:meta])* pub $field:ident : $ty:ty),+ $(,)?
            $($(#[$fmeta])* pub $field: $ty),+
            $($kind(Box<$home::Finding>),)+
            $(crate::elab::error::ElabErrorKind::$kind { .. } => {})+
            ($($finding:ty),+) => {$(
            (format!("{n} indices"), names.join(" "))
            (None, None) => "",
            (None, Some(whole)) => &whole[self.spelled_from as usize..],
            (SideIs::Found.words(), found),
            (SideIs::Required.words(), required),
            (Some(spelled), _) => spelled,
            (whole.as_deref()).filter(|whole| whole.ends_with(&spelled) && !spelled.is_empty());
            (whole.strip_prefix(module))
            )),
            )),
            )),
            )+};
            ),
            ),
            ),
            ),+
            ),+
            ),+
            ),+
            ),+ $(,)?
            ),+ $(,)?
            ),+ $(,)?
            ),+ $(,)?
            .and_then(|rest| rest.strip_suffix('»'))
            .extend(message.plain_readings().iter().cloned());
            .map_or(0, |(_, module)| module.len() as u32),
            .name(item)
            .push_str(&antt_text::words::in_words(&met.figures()).to_string());
            .term(term)
            .unwrap_or(spelled);
            .words(" = ")
            .words(close)
            // (as [`crate::message::Message::advise`] and `advise_perhaps`: what there is leads, and whether the advice may not bear is said of the first)
            // (the one column of an `elim` expression: a case's pattern, as it is written before the `↦`)
            // (written out: `words` returns `&'static str`, and "this " before `Former::part`'s word would be built at run time)
            /// [`Datum::spell_the_imports`] of the finding.
            /// Each variant: its code, its name, and its fields, each with its type as it is written.
            /// Each variant: its code, its name, and its fields, each with its type as it is written.
            /// Each variant: its code, its name, and its fields, each with its type as it is written. (An author need not use it.)
            /// Each variant: none yet.
            /// Every home's table of variants.
            /// What a tactic's own code found, of whatever kind: the one arm that is no kind's.
            ];
            ];
            ];
            _ => format!("({})", part.text),
            _ => None,
            _ => None,
            _ => None,
            _ => None,
            _ => None,
            _ => None,
            _ => None,
            _ => None,
            _ => None,
            _ => None,
            _ => self,
            _ => ShownTerm::of(&self.part().plain()),
            _ => T::of_part(part, by).map(Some),
            a_trial_unfolds: named,
            Added::AGuessWasHeldBack => message.add_a_line(
            Added::ALibraryHasTheName {
            Added::AMotiveBindsTheIndicesFirst { indices } => {
            Added::AnArgumentIsBoundAsABlank => message.add_a_line(
            Added::AnEntryLeavesFieldsOpen { entry } => {
            Added::AnInstanceWasLookedUp { binder, head } => message.advise(format!(
            Added::AnotherCallGaveUp { called, count, too_deep } => {
            Added::APathOfPathsIsASquare { declared } => message.advise_perhaps(format!(
            Added::ATrialBoreTheHintOut { unfolded } => {
            Added::HintsOnUnfoldingDropped {
            Added::HintsOnUnfoldingDropped { .. } => message.drop_the_hints_on_unfolding(),
            Added::HypothesesHadNoInstance { hypotheses } => {
            Added::InOneOfTheCasesCovered {
            Added::LastTriesWereLeftOut => message.add_a_line(
            Added::LongSidesAreShownComputed {
            Added::LongTermsAreShownComputed { terms } => {
            Added::NamesAsWithTheseLines { lines } => {
            Added::NotedByTheParser { note } => message.append(crate::parse::note_in_words(note)),
            Added::NotedByTheScopeChecker { note } => {
            Added::OfAWholePath { path } => message.advise(Wording::said_by(&**path)),
            Added::SealedHere { definitions } => {
            Added::TheCallCouldNotComputeWith {
            Added::TheGoalNamesWhatIsMatchedOn { matched } => {
            Added::TheLineOfATrialThatPassed { line } => {
            Added::TheNameIsAConstructor { name } => message.advise(format!(
            Added::WhatALongSideComputesTo { is, computed } => {
            Added::WhatNoTacticChooses { what, behind, at, edit } => {
            Added::WhatShortTermsComputeTo { terms } => {
            Added::WhatTheSetStandsFor {
            Added::WhatTheTextCannotName { said } | Added::WhatASignatureMayWaitOn { said } => {
            Added::WhatTheyCompute {
            Added::WhatWasSearchedComputesTo { computed } => {
            Added::WhereTheSidesDiffer {
            Added::WhereTheSidesDifferFurtherOn {
            Added::WhereTheValuesDiffer { found, required } => {
            any_tactic::Finding,
            at += 1;
            barred: Vec::new(),
            block: Vec::new(),
            ByATactic(Box<ByATactic>),
            Class::BoundMet => "bound-met",
            Class::CallIllFormed => "call-ill-formed",
            Class::EntryUnusable => "entry-unusable",
            Class::KernelRefusedWhatWasBuilt => "kernel-refused-what-was-built",
            Class::NotDeterminedYet => "not-determined-yet",
            Class::NothingFound => "nothing-found",
            Class::NotSaid => "not-said",
            Class::NotYetSupported => "not-yet-supported",
            close: import.close.clone(),
            Compared::Indices => "indices",
            Compared::Sides => "sides",
            Compared::Types => "types",
            Compared::Values => "values",
            Compared::Values.words(),
            crate::elab::forms::cc::Finding,
            crate::elab::forms::Finding,
            crate::elab::forms::grind::told::Finding,
            crate::elab::forms::grw::Finding,
            crate::elab::forms::omega::Finding,
            crate::elab::forms::rw::Finding,
            crate::elab::forms::simp::Finding
            crate::message::MayDo {
            crate::message::MayDo {
            crate::message::Part::Clipped(term, most) => {
            crate::message::Part::Term(term) => Some(ShownTerm::Term(term.clone())),
            crate::message::Part::Words(words) if *words == crate::elab::NOT_SHOWN => {
            crate::message::Part::Words(words) if *words == crate::elab::SHOWN_FOR_A_PRETYPE => {
            crate::message::Part::Words(words) if *words == SHOWN_WHERE_THE_VARIABLES_ARE_GONE => {
            datum.spell_the_imports(scope);
            datum.spell_the_imports(scope);
            each(self, item);
            export: import.export.clone(),
            false => parts,
            false => self,
            false => self.found.push(part),
            fn boxed(&self) -> ::std::boxed::Box<dyn $crate::matter::OfATactic> {
            fn class(&self) -> $crate::matter::Class {
            fn clone(&self) -> Matter {
            fn code(&self) -> &'static str {
            fn code(&self) -> &'static str {
            fn code(&self) -> &'static str {
            fn code(&self) -> &'static str {
            fn data(&self) -> $crate::matter::Data<'_> {
            fn data(&self) -> $crate::matter::Data<'_> {
            fn data(&self) -> $crate::matter::Data<'_> {
            fn data(&self) -> $crate::matter::Data<'_> {
            fn fields(&self, _: &mut dyn FnMut(&'static str, &dyn $crate::matter::Datum)) {
            fn fields(&self, each: &mut dyn FnMut(&'static str, &dyn $crate::matter::Datum)) {
            fn fields(&self, each: &mut dyn FnMut(&'static str, &dyn $crate::matter::Datum)) {
            fn found(&self) -> &dyn Found {
            fn from(finding: $name) -> $crate::matter::Matter {
            fn from(finding: $name) -> $crate::matter::Matter {
            fn has_forms(&self) -> bool {
            fn kind(&self) -> $crate::elab::error::ElabErrorKind {
            fn kind(&self) -> $crate::elab::error::ElabErrorKind {
            fn kind(&self) -> $crate::elab::error::ElabErrorKind {
            fn kind(&self) -> $crate::elab::error::ElabErrorKind {
            fn of_part(part: &$crate::matter::Part, by: &mut dyn $crate::matter::Makes) -> ::std::option::Option<Self> {
            fn of_part(part: &$crate::matter::Part, by: &mut dyn $crate::matter::Makes) -> ::std::option::Option<Self> {
            fn of_part(part: &$crate::matter::Part, by: &mut dyn $crate::matter::Makes) -> ::std::option::Option<Self> {
            fn put_named(&self, to: &mut $crate::wire::Out) -> ::std::option::Option<()> {
            fn same_as(&self, other: &dyn $crate::matter::OfATactic) -> bool {
            fn spell_the_imports<'s>(&mut self, scope: &dyn ::std::ops::Fn() -> &'s $crate::message::OwnScope) {
            fn spell_the_imports<'s>(&mut self, scope: &dyn ::std::ops::Fn() -> &'s $crate::message::OwnScope) {
            fn spell_the_imports<'s>(&mut self, scope: &dyn ::std::ops::Fn() -> &'s $crate::message::OwnScope) {
            fn variant(&self) -> &'static str {
            fn variant(&self) -> &'static str {
            fn variant(&self) -> &'static str {
            fn word(&self, _: &mut $crate::matter::Wording) {
            form,
            found: Box::new(finding),
            found: self.found.boxed(),
            head: self.head.as_ref().map(|head| (head, self.operator)),
            if !self.advice.is_empty() {
            if !self.advises() {
            if k > 0 {
            if one[k] != other[k] {
            implicit: None,
            implicit: self.implicit,
            in_a_body: false,
            inner.found.is_empty() && inner.advice.is_empty() && !inner.advising,
            instance: false,
            k += 1;
            KindOfATactics::CannotInfer => Kind::CannotInfer,
            KindOfATactics::NoProofFound => Kind::NoProofFound,
            KindOfATactics::NotYetSupported => Kind::NotYetSupported,
            KindOfATactics::RewriteIntoPretype => Kind::RewriteIntoPretype,
            KindOfATactics::RewriteMotiveIllTyped => Kind::RewriteMotiveIllTyped,
            KindOfATactics::RewriteNeedsPath => Kind::RewriteNeedsPath,
            KindOfATactics::RewriteNoOccurrence => Kind::RewriteNoOccurrence,
            KindOfATactics::RewriteUndetermined => Kind::RewriteUndetermined,
            KindOfATactics::TacticRefused => Kind::TacticRefused,
            KindOfATactics::TypeMismatch => Kind::TypeMismatch,
            laws: None,
            left: self.arguments,
            let implicit = place.implicit.as_ref().filter(|_| top.tuple.is_none());
            let names: Vec<String> = (1..=n).map(|k| format!("i{k}")).collect();
            let place = self.places.get(at).filter(|_| top.left > 0);
            let Some(left) = left.checked_sub(1) else {
            let Some(place) = place else {
            let top = open.last_mut().expect("the columns' own is popped last");
            let whole = |text: &str| Written {
            Limit::Bytes => self.speaks_of_raising(crate::message::RunLimit::Memory),
            Limit::Steps | Limit::Toil => self.speaks_of_raising(crate::message::RunLimit::Steps),
            match &place.holds {
            match datum.data() {
            matter.fields(&mut |_, field| deeper = deeper || holds_one(field, 16));
            Matter::BoundaryMismatch(finding) => finding.of_a_match(),
            Matter::ByATactic(by) => Some(by),
            Matter::CannotInfer(finding) => finding.of_a_match(),
            Matter::ClauseNotConfirmed(finding) => finding.of_a_match(),
            Matter::ConstructorArity(finding) => finding.of_a_match(),
            Matter::ConstructorOfWrongType(finding) => finding.of_a_match(),
            Matter::DependsOnUnadmitted(finding) => finding.of_a_match(),
            Matter::ExpectedDataType(finding) => finding.of_a_match(),
            Matter::ExpectedFunctionType(finding) => finding.of_a_match(),
            Matter::ExpectedRecord(finding) => finding.of_a_match(),
            Matter::ExpectedType(finding) => finding.of_a_match(),
            Matter::IndexEquationNotSolved(finding) => finding.of_a_match(),
            Matter::Internal(finding) => finding.of_a_match(),
            Matter::MissingCases(finding) => finding.of_a_match(),
            Matter::NotExactSplit(finding) => finding.of_a_match(),
            Matter::NotStructural(finding) => finding.of_a_match(),
            Matter::NotYetSupported(finding) => finding.of_a_match(),
            Matter::OverlappingClauses(finding) => finding.of_a_match(),
            Matter::Scope(finding) => finding.of_a_match(),
            Matter::TypeMismatch(finding) => finding.of_a_match(),
            Matter::UnreachableClause(finding) => finding.of_a_match(),
            Matter::Unsupported(finding) => finding.of_a_match(),
            may_be_unfolded: named.iter().cloned().map(shut).collect(),
            message.forget_its_matter();
            module: (whole
            module: import.module.clone(),
            named,
            native: Vec::new(),
            None => match self.parts.into_iter().next() {
            None if let Some([]) = self.tuple => {
            None if let Some(labels) = self.tuple => {
            NotWritten::APretype => "a-pretype",
            NotWritten::APretype => crate::elab::SHOWN_FOR_A_PRETYPE,
            NotWritten::ItsVariablesAreGone => "its-variables-are-gone",
            NotWritten::ItsVariablesAreGone => SHOWN_WHERE_THE_VARIABLES_ARE_GONE,
            NotWritten::TooManySteps => "too-many-steps",
            NotWritten::TooManySteps => crate::elab::NOT_SHOWN,
            open: import.open.clone(),
            out_of_reach,
            Part::Absent => Some(false),
            Part::Absent => Some(None),
            Part::Absent => Some(Vec::new()),
            Part::Flag(it) => Some(*it),
            Part::List(all) => all.iter().map(|it| T::of_part(it, by)).collect(),
            Part::Number(below, n) => Some(if *below {
            Part::Number(false, n) => (*n).try_into().ok(),
            Part::Number(false, n) => (*n).try_into().ok(),
            Part::Number(false, n) => Some(*n),
            Part::Wide(n) => Some(*n),
            Part::Word(it) => Some(WordsOfATactic::said(it.clone())),
            parts,
            parts: Vec::new(),
            Piece::Atom(atom) => atom,
            Piece::Hole => holes.next().map_or("_", |hole| &**hole),
            pub const HOMES: &'static [Variants] = &[$($home::Finding::VARIANTS),+];
            pub const VARIANTS: $crate::matter::Variants = &[
            pub const VARIANTS: $crate::matter::Variants = &[
            pub const VARIANTS: $crate::matter::Variants = &[
            pub const VARIANTS: $crate::matter::Variants = &[];
            pub mod $home {
            pub(crate) fn spell_the_imports<'s>(&mut self, scope: &dyn Fn() -> &'s crate::message::OwnScope) {
            return false;
            return;
            said.push(part);
            says,
            self.advice.extend(advice.iter().cloned());
            self.advised_by_what_is_held = true;
            self.joins_what_is_held = true;
            self.part(part.clone());
            self.part(part.clone());
            self.perhaps = true;
            self.raising[limit as usize] = true;
            Shape::Prefix if at_most == Shape::Prefix => part.text.clone(),
            Shape::Whole => part.text.clone(),
            ShownTerm::Clipped(term, before) => ShownTerm::Clipped(term, before.min(most)),
            ShownTerm::Clipped(term, most) => crate::message::Part::Clipped(term.clone(), *most),
            ShownTerm::NotWritten(_) => self,
            ShownTerm::NotWritten(why) => crate::message::words(why.words()),
            ShownTerm::NotWritten(why) => ShownTerm::NotWritten(why),
            ShownTerm::Term(term) => crate::message::Part::Term(term.clone()),
            ShownTerm::Term(term) => ShownTerm::Clipped(term, most),
            SideIs::EarlierPartOf { former } => match former {
            SideIs::Expected => "expected",
            SideIs::Found => "found",
            SideIs::Left => "left",
            SideIs::LeftHandSide => "the left-hand side",
            SideIs::OfAnotherMember => "another member's",
            SideIs::OfOneMember => "one member's",
            SideIs::OfTheCall => "the call's",
            SideIs::OfTheConstructor => "the constructor's",
            SideIs::OfTheExpectedType => "the expected type's",
            SideIs::OfTheHypothesis => "the hypothesis's",
            SideIs::Required => "required",
            SideIs::Right => "right",
            SideIs::RightHandSide => "the right-hand side",
            SideIs::TheCap => "the cap",
            SideIs::ThisPartOf { former } => match former {
            Some((head, _)) if self.parts.is_empty() => (head.spelled().to_string(), Shape::Whole),
            Some((head, operator)) => {
            spelled: an_end.is_none().then(|| spelled.into()),
            spelled_from: an_end.map_or(0, |whole| (whole.len() - spelled.len()) as u32),
            tactic: None,
            tactic: self.tactic.clone(),
            text,
            top.left -= 1;
            true => crate::message::Parts::default(),
            true => self.clipped(MOST),
            true => {
            tuple: None,
            what: self.what,
            whole,
            word: import.word.clone(),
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
            } => message.add_aside(&in_the_case(case, *unnamed_parts)),
            } => message.drop_the_hint_on_native_operations(),
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            } else {
            }),
            },
            },
            },
            },
            },
            };
            };
            };
        "(The type of what this `elim` matches on has {has}. A motive binds the indices first, then the value: `as (λ {names} x. …)`.)"
        "(The type that is expected here names `{x}`, which this `elim {x} [ … ]` matches on. With no motive that type stays as it is in every case: `{x}` is not replaced by the case's constructor. Write the motive, `elim {x} as (λ k. …) [ … ]`, or match on `{x}` by clauses.)"
        #[derive(Clone, PartialEq, Eq, Debug)]
        #[derive(Clone, PartialEq, Eq, Debug)]
        #[derive(Clone, PartialEq, Eq, Debug)]
        #[derive(Clone, PartialEq, Eq, Debug)]
        #[derive(Clone, PartialEq, Eq, Debug)]
        #[derive(Clone, PartialEq, Eq, Debug)]
        #[derive(Clone, PartialEq, Eq, Debug)]
        #[derive(PartialEq, Eq, Debug)]
        #[non_exhaustive]
        #[non_exhaustive]
        #[non_exhaustive]
        #[non_exhaustive]
        #[non_exhaustive]
        #[non_exhaustive]
        #[non_exhaustive]
        $(
        $(#[doc = $doc:literal])+
        $(#[doc = $doc:literal])+
        $(#[doc = $doc:literal])+
        $(#[doc = $doc:literal])+
        $(#[doc = $doc:literal])+
        $(#[doc = $doc:literal])+
        $(#[doc = $doc:literal])+
        $(#[doc = $doc])+
        $(#[doc = $doc])+
        $(#[doc = $doc])+
        $(#[doc = $doc])+
        $(#[doc = $doc])+
        $(#[doc = $doc])+
        $(#[doc = $doc])+
        $($($(const _: () = assert!($crate::matter::may_name_a_field(stringify!($field)));)+)?)+
        $(const _: () = assert!($crate::matter::may_name_a_field(stringify!($field)));)+
        $crate::drafted!($name; $($variant $({ $($field),+ })?),+);
        $crate::drafted!($name; $($variant = $code in $kind, $class $({ $($field),+ })?),+);
        $crate::drafted!(struct $name { $($field),+ });
        $crate::shaped!(@walk $name; $($variant $({ $($field),+ })?),+);
        $crate::shaped!(@walk $name; $($variant $({ $($field),+ })?),+);
        $crate::shaped!(@walk $name; $($variant $({ $($field),+ })?),+);
        $crate::shaped!(@walk $name; $($variant $({ $($field),+ })?),+);
        $crate::wire!(enum $name { $($variant $({ $($field),+ })?),+ });
        $crate::wire!(never $name);
        $crate::wire!(struct $name { $($field),+ });
        $crate::wire!(struct $name(it));
        && !same(name.as_bytes(), b"added")
        && !same(name.as_bytes(), b"cut")
        && !same(name.as_bytes(), b"form")
        && !same(name.as_bytes(), b"since")
        &*self.found
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &self.0
        &self.0
        &self.0
        &self.0
        &self.0
        &self.0
        &self.0.0
        &self.0.1
        &self.close
        &self.export
        &self.module
        &self.open
        (&*self.found as &dyn std::any::Any).downcast_ref()
        (**self).data()
        (**self).spell_the_imports(scope);
        (*one, *other) = (ShownTerm::of(&first), ShownTerm::of(&second));
        (self.found, advice, self.perhaps)
        (self.module > 0).then(|| &whole[..self.module as usize])
        (self.text).push_str(&crate::names::brackets(item.instance, given));
        (self.text).push_str(&crate::names::brackets(item.instance, given));
        (self.text).push_str(&crate::names::brackets(item.instance, inside));
        (self.text).push_str(&crate::names::brackets(item.instance, item.spelled()));
        )
        )))
        )))
        )))
        )+
        );
        );
        .clause(case);
        .collect();
        .find(|it| it.0 == name)
        .iter()
        .map(|piece| match piece {
        .map_or(&Part::Absent, |it| &it.1);
        // (A clause is an edge, even an empty one: the string in hand ends here, as it did where the old expression put the clause between two strings.)
        // (a finding is built by value in the frame of the function that finds it, at the size of the LARGEST variant of its home)
        // (a finding is built by value in the frame of the function that finds it, at the size of the LARGEST variant of its home)
        // (a finding is built by value in the frame of the function that finds it, at the size of the LARGEST variant)
        // (by the name without its escape, as the place that says this has always gone: `{ «--x» = e}`)
        // (each home is a kind's, and every kind has one: a match with no `_` arm)
        // (No `From<$name> for Matter`: [`$crate::tactic::At::found`] and its second form, `At::told_anew`, alone make an error of it.)
        // (Not derived: a derived `clone` is compiled again in every codegen unit that clones an error, 150 KB each time.)
        // (One text for the whole name, the module's name and the spelling, where that can be: a value can hold every name of a large declaration, once for each error. The form is decided by the three alone, so that two
        // (what is held is spelled only inside another message from here on, where the audit does not look into it: so it is looked at now)
        // (where a held message has advised already, that leads as before, and this follows it)
        // equal names are held alike, and `==` can go field by field.)
        /// `_` arm; on the day that the work is done the attribute goes, in one notice.
        /// `actual`, likewise
        /// `expected`, printed further than the message quotes it
        /// a `use` line asks another module for it
        /// as the file is to write it once a line is added
        /// how many indices that type has
        /// it has more members than those
        /// it may not bear on the refusal, and stands behind it
        /// it shows a part under a name that no text gave it
        /// its first members, each as it is written where it is declared
        /// its whole name (`report::Asked::written_as`). In a host's group it is the name as declared, and nothing has tested whether the host's text can write that.
        /// none if the refusal's own advice has it
        /// none in a text that a host built
        /// the body of one of them was refused; else they have holes
        /// the case in which it was refused
        /// the depth stays bounded.)
        /// the first side, as it is now shown
        /// the likeliest first
        /// the names on the run's line, as the file can write them
        /// the text spells it otherwise
        /// the variable, as the `elim` writes it
        /// those of the two that gave way, and the refusal's other long terms that did
        /// What the matter is: one arm for each kind of error, with that kind's findings. NOT YET CLOSED: variants arrive while antt's messages are converted, so a match wants a
        /// What the run added to the line, in the order in which it was asked for. Each is spelled as the declaration's own line can write it, where antt knows such a name, else by
        /// Whether a message is held somewhere in `datum`. (With fuel, as every walk over the declared types has; where it runs out the answer is yes: the message then loses its matter, and
        1 => ("1 index".to_string(), "i".to_string()),
        _ => None,
        actual: ShownTerm,
        actual_further: ShownTerm,
        Added::WhatASignatureMayWaitOn { said }
        alike: impl Fn(&crate::message::Part, &crate::message::Part) -> bool,
        and_more: bool,
        any_tactic::Finding::VARIANTS,
        APretype,
        assert!(
        at: Option<crate::message::Place>,
        behind: bool,
        between: &'static str,
        bool,
        by.lacks(name);
        by.other(part)
        by.other(part)
        by.other(part)
        by.other(part)
        by.other(part)
        by.other(part)
        by.other(part)
        ByATactic {
        ByATactic {
        case: Box<crate::matter::matches::Skeleton>,
        clause.word(&mut to);
        clause.word(self);
        Clipped(a, b),
        compared: Compared,
        compared: Compared,
        compared: Compared,
        Computed { is, term, computed }
        const _: () = assert!(::std::mem::size_of::<$name>() <= $crate::matter::LARGEST_FINDING);
        const _: () = assert!(std::mem::size_of::<$name>() <= $crate::matter::LARGEST_FINDING);
        const _: () = assert!(std::mem::size_of::<$name>() <= $crate::matter::LARGEST_FINDING);
        const _: fn(&crate::elab::error::ElabErrorKind) = |kind| match kind {
        const MOST: u32 = 300;
        crate::elab::forms::cc::Finding::VARIANTS,
        crate::elab::forms::Finding::VARIANTS,
        crate::elab::forms::grind::told::Finding::VARIANTS,
        crate::elab::forms::grw::Finding::VARIANTS,
        crate::elab::forms::omega::Finding::VARIANTS,
        crate::elab::forms::rw::Finding::VARIANTS,
        crate::elab::forms::simp::Finding::VARIANTS,
        crate::message::Message::worded(to.done(), brought, matter)
        crate::message::Part::tell_apart(&mut first, &mut second, alike);
        crate::report::where_they_differ(
        crate::wire!(enum Matter { ByATactic(by), $($kind(finding)),+ });
        Data::Declared(*self)
        Data::Declared(DeclaredSyntax::of_a_reserved_word(*self))
        Data::EndingToken(self)
        Data::Flag(*self)
        Data::Held(self)
        Data::Import(self)
        Data::ImportRefused(self)
        Data::KernelsKind(*self)
        Data::Level(self)
        Data::Limit(*self)
        Data::LimitMet(*self)
        Data::Many(self.iter().map(|item| item as &dyn Datum).collect())
        Data::Meta(self)
        Data::Name(self)
        Data::NamePart(self)
        Data::NotHad(self)
        Data::NotYet(self)
        Data::Number(*self as u64)
        Data::Number(*self)
        Data::Number(u64::from(*self))
        Data::Path(self)
        Data::Place(*self)
        Data::Quoted(self)
        Data::Signed(*self)
        Data::Span(*self)
        Data::Syntax(self)
        Data::Term(self)
        Data::WordsOfATactic(self)
        DeclaredSyntax(option.word)
        DeclaredSyntax(shape.shown)
        DeclaredSyntax(word.spelling())
        definitions: Vec<NamedItem>,
        edit: Option<NotYet>,
        EndingToken(until.into())
        expected: ShownTerm,
        expected_further: ShownTerm,
        false => "`.)",
        FilePath(path.display().to_string().into())
        fn holds_one(datum: &dyn Datum, left: u32) -> bool {
        for (k, item) in items.iter().enumerate() {
        for datum in self {
        for limit in message.raising() {
        for part in clause.parts() {
        for part in held.message().found() {
        for part in to.done().0 {
        found: ShownTerm,
        HeldMessage(Box::new((kind, message)))
        HintInPlaceOfAReason,
        HowAProofOfCcWent,
        HowToNameWhatAnActionGave,
        if !self.advises() {
        if deeper {
        if let Some(advice) = message.advice() {
        if let Some(datum) = self {
        if let Some(matter) = message.matter() {
        if one.len() != other.len() {
        if self.text.is_empty() {
        impl $crate::matter::Datum for $name {
        impl $crate::matter::Datum for $name {
        impl $crate::matter::Datum for $name {
        impl $crate::matter::Datum for $name {
        impl $crate::matter::Found for $name {
        impl $crate::matter::Found for $name {
        impl $crate::matter::Found for $name {
        impl $crate::matter::Found for $name {
        impl $crate::matter::OfATactic for $name {
        impl $crate::matter::Shaped for $name {
        impl $crate::matter::Shaped for $name {
        impl $crate::matter::Shaped for $name {
        impl $crate::matter::Worded for $name {
        impl $name {
        impl $name {
        impl $name {
        impl $name {
        impl Clone for Matter {
        impl From<$name> for $crate::matter::Matter {
        impl From<$name> for $crate::matter::Matter {
        impl Matter {
        ImportedSyntax {
        indices: usize,
        inner.text
        inside.push_str(&term.part().print());
        it.downcast().ok().map(|it| *it)
        item: &NamedItem,
        items: &[T],
        ItsVariablesAreGone,
        kind: crate::elab::error::ElabErrorKind,
        let (mut first, mut second) = (one.part(), other.part());
        let (open, close) = crate::names::bracket_pair(item.instance, &inside);
        let (text, form) = match self.head {
        let advice = self.advises().then_some(self.advice);
        let an_end =
        let before_a_dot = |(whole, module): (&str, &str)| {
        let bracketed = |part: &Written<'_>, at_most: Shape| match part.form {
        let brought = (std::mem::take(&mut to.plainly), to.raising);
        let given = format_args!("{} = _", item.spelled());
        let given = format_args!("{} = …", item.spelled());
        let given = format_args!("{} = …", text.text().unwrap_or("…"));
        let inside = Wording::in_one_string(says);
        let inside = Wording::in_one_string(says);
        let it = self.made(part, std::any::TypeId::of::<T>())?;
        let matter = matter.into();
        let message = held.message();
        let mut at = 0;
        let mut deeper = false;
        let mut inner = Wording::default();
        let mut inside = unescaped.to_string();
        let mut k = 0;
        let mut open = vec![Open {
        let mut said = crate::message::Parts::default();
        let mut to = Wording::default();
        let mut to = Wording::default();
        let name = text.text().unwrap_or("…");
        let name: Box<str> = crate::wire::Wire::take(from)?;
        let parts = match parts.is_empty() {
        let parts = self.parts.strip_prefix(prefix)?;
        let said = reason::Reason(vec![reason::Clause::DoNotUnfold {
        let shut = |named| reason::Shut {
        let spelled = item.spelled();
        let tactic = crate::wire::Wire::take(from)?;
        let text = crate::message::Part::Unsorted(std::mem::take(&mut self.text));
        let unescaped = (spelled.strip_prefix('«'))
        let whole = self.whole.as_deref()?;
        let whole = |item: &NamedItem| item.whole().expect("a definition has a whole name").into();
        line: Vec<NamedItem>,
        lines: Vec<crate::message::Import>,
        loop {
        macro_rules! one_of {
        match &self {
        match (&self.spelled, &self.whole) {
        match met.limit() {
        match part {
        match part {
        match part {
        match part {
        match part {
        match part {
        match part {
        match part {
        match part {
        match self {
        match self {
        match self {
        match self {
        match self {
        match self {
        match self {
        match self {
        match self {
        match self {
        match self {
        match self.advising {
        match self.print().len() > MOST as usize {
        matched: NamedItem,
        matter.word(&mut to);
        Matter::ByATactic(Box::new(ByATactic::of(finding)))
        members: Vec<Quoted>,
        message.audit();
        message.show_instead(&term.stated.part(), &term.computed.part());
        MetaName(name.into())
        module: Option<&str>,
        module: Option<&str>,
        mut each: impl FnMut(&mut Wording, &T),
        mut message: crate::message::Message,
        mut self,
        n => {
        name: NamedItem,
        NamedItem {
        NamePart(part.into())
        None
        None
        None
        NotWritten(a),
        NotYet { what, parts }
        NotYet::of(what, parts)
        on_a_line: bool,
        on_unfolding: bool,
        one: &mut ShownTerm,
        one: Computed,
        one: Side,
        one: Side,
        one_of!(
        Option<Vec<crate::message::Part>>,
        other: &mut ShownTerm,
        other: Computed,
        other: Side,
        other: Side,
        out_of_reach: bool,
        out_of_reach: bool,
        Part::Form(form, fields) => Some((form, fields)),
        Part::Word(form) => Some((form, &[])),
        piece: impl FnOnce(&ImportedSyntax) -> &str,
        pub enum $name {
        pub enum $name {
        pub enum $name {
        pub enum $name {
        pub enum $name {}
        pub enum $name:ident in $kind:ident {
        pub enum $name:ident in $kind:ident {
        pub enum $name:ident in $kind:ident {}
        pub enum $name:ident of a tactic {
        pub enum $name:ident {
        pub enum Matter {
        pub struct $name {
        pub struct $name(pub $ty);
        pub struct $name:ident {
        pub struct $name:ident(pub $ty:ty);
        Quoted(text.map(Into::into))
        refused: bool,
        required: ShownTerm,
        respelled: bool,
        return None;
        said
        says(&mut inner);
        says: impl FnOnce(&mut Wording),
        says: impl FnOnce(&mut Wording),
        scope().spell(self);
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
        self.0
        self.0.1.spell_the_imports(scope);
        self.0.as_deref()
        self.advice()
        self.advice();
        self.advising = true;
        self.advising || self.advised_by_what_is_held
        self.as_ref().map_or(Data::Absent, Datum::data)
        self.close_the_string();
        self.close_the_string();
        self.close_the_string();
        self.close_the_string();
        self.close_the_string();
        self.close_the_string();
        self.close_the_string();
        self.declared(&DeclaredSyntax::of_a_reserved_word(word))
        self.found().code()
        self.found().fields(each);
        self.found().kind()
        self.found().word(to);
        self.found.class()
        self.found.extend(message.found().iter().cloned());
        self.found.put_named(to)
        self.instance
        self.instance = instance;
        self.joins_what_is_held = !self.advice.is_empty();
        self.out_of_reach
        self.part().print()
        self.part(crate::message::Part::AsPrinted(Wording::in_one_string(
        self.part(crate::message::Part::Import(Box::new(line.clone())))
        self.part(crate::message::Part::ImportRefused(Box::new(why.clone())))
        self.part(crate::message::Part::MayDo(Box::new(
        self.part(crate::message::Part::MayDo(Box::new(
        self.part(crate::message::Part::NotHad(Box::new(bars.clone())))
        self.part(crate::message::Part::Notion(notion))
        self.part(crate::message::Part::Place(place))
        self.part(crate::message::Part::ToDo(Wording::in_one_string(says)))
        self.part(crate::message::words(Wording::in_one_string(says)))
        self.part(term.part())
        self.parts.as_slice()
        self.parts.is_empty()
        self.parts.spell_the_imports(scope);
        self.plainly
        self.put(part);
        self.put(text);
        self.raising[limit as usize] = true;
        self.tactic == other.tactic && self.found.same_as(&*other.found)
        self.tactic.as_ref()
        self.tactic.get_or_insert_with(tactic);
        self.tactic.put(to)?;
        self.text
        self.text.push_str(&crate::names::braces(inside));
        self.text.push_str(&crate::names::brackets(instance, given));
        self.text.push_str(&crate::names::brackets(instance, name));
        self.text.push_str(&crate::names::in_a_list(item.spelled()));
        self.text.push_str(&format!("U+{code_point:04X}"));
        self.text.push_str(&n.to_string());
        self.text.push_str(&n.to_string());
        self.text.push_str(&skeleton.written());
        self.text.push_str(&term.part().print().into_text());
        self.text.push_str(english);
        self.text.push_str(file.text());
        self.text.push_str(item.spelled());
        self.text.push_str(level.as_str());
        self.text.push_str(name.as_str());
        self.text.push_str(part.text());
        self.text.push_str(piece(syntax));
        self.text.push_str(said.text());
        self.text.push_str(syntax.text());
        self.text.push_str(text.text().unwrap_or("…"));
        self.text.push_str(token.text());
        self.what
        self.whole.as_deref()
        self.why.spell_for(scope);
        self.why.spell_for(scope);
        self.word.as_deref()
        self.words(open)
        self.written_naming(&|_| None)
        Self: Sized,
        Self::sharing(None, None, name.to_string(), false)
        Self::sharing(whole.map(Into::into), module, spelled, out_of_reach)
        SentenceOfTheKernel,
        set: Quoted,
        ShownLevel(text.into())
        ShownTerm::of(&self.part().of_a_term_that_failed_its_check())
        ShownTerm::try_of(part).expect("a printer gives a term, or the words that stand for one")
        Some(NotYet {
        spelled: String,
        spelled: String,
        syntax: &ImportedSyntax,
        T::of_part(part, by).map(Box::new)
        Term(a),
        terms: Vec<ShownComputed>,
        TheComparisonThatALimitStopped,
        told: Told,
        TooManySteps,
        true
        true
        true => "`; to name its parts, write it as a case of its own.)",
        unfolded: Vec<NamedItem>,
        unfolds: &[NamedItem],
        unnamed_parts: bool,
        use clauses::Former;
        use crate::elab::error::ElabErrorKind as Kind;
        use crate::elab::error::Limit;
        Vec<crate::message::Part>,
        what: NotYet,
        WhatAMetavariableStandsFor,
        WhatAnInternalCheckSaid,
        WhatAnttTextSays,
        WhatASearchLeftUnsearched,
        WhatATacticWasDeciding,
        WhatATaskWasDeciding,
        WhatDecidesAMetavariable,
        WhatIsToBeDetermined,
        WhatIsWrongWithTheNativeExtensionsNamed,
        WhatMakesItAPretype,
        WhatMeetsABoundary,
        WhatTheSystemSaid,
        WhatWasSaidOfAUseOfASyntax,
        WhereOccurrencesStand,
        while k < one.len() {
        whole: Option<&str>,
        whole: Option<std::sync::Arc<str>>,
        WhyAHostSaysThatATextIsNoModule,
        WhyAModuleNameIsNotUsable,
        WhyAProjectFileCannotBeUsed,
        WhyNothingIsDerived,
        WhyOfTheLoader,
        WhyThePreludeFailed,
        Wording::in_one_string(|to| clause.word(to))
        WordsOfATactic(words.into())
        Written {
        || atoms::holes(operator) != holes.len()
        || operator.contains('.')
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
        })
        };
        };
        };
        };
        };
        };
        }]);
        }];
    !same(name.as_bytes(), b"code")
    #[doc(hidden)]
    #[doc(hidden)]
    #[doc(hidden)]
    #[must_use]
    #[must_use]
    #[must_use]
    &'static [(&'static str, &'static str)],
    &'static str,
    &'static str,
    (
    (
    (
    (
    (
    (
    (
    ($($kind:ident => $home:ident),+ $(,)?) => {
    ($($kind:ident => $home:ident),+ $(,)?) => {
    (@kernels $finding:ident, $kernels:ident) => { antt_terms::ErrorKind::$kernels };
    (@kernels $finding:ident, ItsOwn) => { $finding.kind_that_it_holds() };
    (@walk $name:ident; $($variant:ident $({ $($field:ident),+ })?),+) => {
    )
    )
    ) -> &mut Wording {
    ) -> &mut Wording {
    ) -> &mut Wording {
    ) -> &mut Wording {
    ) -> (
    ) -> HeldMessage {
    ) -> NamedItem {
    ) -> NamedItem {
    ) => {
    ) => {
    ) => {
    ) => {
    ) => {
    ) => {
    ) => {
    ) {
    ) {
    + Datum
    + Send
    + std::any::Any
    + std::fmt::Debug
    + std::panic::RefUnwindSafe
    + std::panic::UnwindSafe
    + Sync
    // (as the sentence shows them, and as they read plainly)
    // (the kernel's kind of a variant of the arm below: the one that it names, or for `ItsOwn` the one that it holds)
    // a home in which nothing is converted yet: it stands, so that `Matter` has an arm for every kind from the first day
    // the findings of a kind that holds one of the kernel's own kinds: each variant names which, after `of`. But for `kind`, word for word the arm above
    // what a tactic's code finds: each variant names, after its code, the kind of the error that is made of it and what sort of failure it is
    /// ([`crate::elab::error::ElabError::with_sides_that_part_further_on`]).
    /// ([`crate::message::Message::spell_the_imports`]), and one that the data do not hold would be worded anew as it was first made.
    /// ([`crate::names::brace_pair`]). It is text like what stands around it, and may hold what a string may hold ([`Self::in_one_string`]).
    /// ([`Self::speaks_of_raising`]).
    /// (`tests::the_makers_of_a_datum_are_called_in_six_files`). `module`: the name of the module that declares the item, which is the beginning of `whole` up to one of its dots;
    /// (A clause that says nothing has no part: an empty string among a message's parts can take another's plain reading.)
    /// (found, advice, whether the advice may not bear)
    /// (required)" ([`begin_with_where_the_values_differ`]).
    /// (shared with the kernel's table where the maker has the name from there: [`NamedItem::sharing`])
    /// (TO COME: the printers give a `ShownTerm` themselves, so that nothing is known again by its words.)
    /// (with those that the sentence itself speaks of raising: [`Wording::speaks_of_raising`])
    /// [`Added::WhatASignatureMayWaitOn`] of definitions that the module may unfold.
    /// [`Added::WhereTheSidesDiffer`] of two types that the message's cap has cut: the clause is made of the two printed further, where those show more than the two as they are quoted
    /// [`Added::WhereTheSidesDiffer`] of two VALUES, what a case gives at a face and what is required there: "as printed, the two values differ only where one has … (found) … and the other has …
    /// [`crate::elab::error::ElabError::reclassed`].)
    /// [`crate::elab::error::ElabError::with_sides`] hand it a NAME as a side, which is a string; and of words that are none of [`NotWritten`]'s.
    /// [`crate::message::Message::advise`] joins.
    /// [`crate::message::Part::tell_apart`] for two terms that one finding holds against each other. If the two read alike by `alike`,
    /// [`crate::message::Print`] has no `Display`: `&*t.print()`, or `.into_text()`. It is the plain print: where the sentence shows a stuck eliminator as the call that the author wrote, this
    /// [`NamedItem::made`] of a whole name that is held already, as the kernel's table holds its items' names: the text is shared and not copied. For the same three files.
    /// [`NotYet::of`] FOR ANTT'S OWN TACTICS, while they are converted. Public only because they may name nothing that is not. It is counted with the other makers.
    /// [`Self::braced_given`] of the author's own text: `{name = …}`, with the brace kept from the name as in [`Self::braced_quoted`].
    /// [`Self::braced`] of the author's own text: `{name}`, with the brace kept from a `-` or a `!` at either end of the name. `{-` would open a comment and `{!` a probe in the file of a reader who copies
    /// [`Self::in_braces`], in the brackets of the implicit argument `item`.
    /// [`Self::may_do`] for the hint on native operations: no trial unfolds them, and it can go alone ([`crate::message::MayDo::on_natives`]).
    /// [`Self::name`], as the list of a `from` line has it ([`crate::names::in_a_list`]).
    /// [`Self::written`], with what `name` gives for a place, by its position, where a blank would stand.
    /// [`ShownTerm::try_of`] of a part made by one of `Elab`'s printers: a term, or the words that stand for one (`Elab::ready_to_show`). A part from anywhere else is a fault
    /// [`Wording::clause`]. The clause may say words, names, quoted text, numbers and levels. IT PANICS if the clause says a part that stands by itself (a term, a place, a hint, a held message), or begins to advise: a string has
    /// `"form"` (`report::matter_json`): so to rename one changes the report, and wants a notice. It is pinned when the enums are closed, and not before.
    /// `c x y`: in brackets as an argument, bare in an operator's hole
    /// `do` that ends one (`scope::noting_how_far_a_tail_reaches`).
    /// `items`, each said by `each`, with `between` between each two.
    /// `names.rs`, of a refusal of a name that is no error yet.
    /// `None` where no run said whose call it was: the finding was told anew inside its own run ([`crate::elab::error::ElabError::told_anew`]), or was made outside a run. A finding that is told
    /// `None`: what stands there was built by a host and stands in no text. (A sentence then has `…`.)
    /// `omega` said of the goal. What that message advises is left out, since it advises on a call that the author did not write; so are its plain readings and the limits that it
    /// `part-from-a-lower-step-cannot-be-used`'s sentence as a why of its own, to that variant.
    /// `Part::clipped` cuts the fixed words that stand for an unwritten term, and [`ShownTerm::try_of`] then no longer recognizes them.)
    /// `part` goes where the sentence stands: into what was found, or into the advice. Advice of the sentence's own that follows a held message's is joined to it as
    /// `says` may say words and numbers, which make ONE part, as the `format!` string did ([`Self::in_one_string`]).
    /// `x ∷ xs`: in brackets in both
    /// `{name = _}`
    /// `{name = term}`, as an implicit argument is given by its name. The term is a part that stands by itself; whether a brace wants a space goes by the first character of the name, unescaped,
    /// `{name = …}`, as an implicit argument is given by its name.
    /// `{name}`, as an implicit binder is written ([`crate::names::braces`]); `⦃name⦄` of an instance argument, here and in [`Self::braced_given`] and [`Self::braced_given_as`].
    /// A `use` line to write. IT IS A FIELD OF WHAT IS WORDED, never a line that `word` makes for itself: a line is spelled late, through the data
    /// A character by its number, as Unicode writes one: `U+200B`.
    /// A clause about antt's own print of two terms ([`crate::message::Part::AsPrinted`]). AN EMPTY ONE IS KEPT: the table of plain readings goes by it.
    /// A clause after what was found, for each short term that the refusal quotes and that reads otherwise when computed, as a hole's goal is. The clauses are antt's own print.
    /// a clause that is not converted yet
    /// a clause's left-hand side (13.7)
    /// A field could not be made.
    /// a file's path, as the run saw it
    /// a held message's advice stands in `advice` ([`Wording::held`])
    /// A hint that may not bear on this refusal ([`crate::message::Part::MayDo`]). `unfolds`: the definitions that it advises to unfold, if it does, each of which must have a whole
    /// A hint that says what to write or do, kept among what was found ([`crate::message::Part::ToDo`]).
    /// a hint that stands where a reason would, made as a string by the place that refuses (`Legend::may_do`, for one); each converted with the place that makes it
    /// A left-hand side, as a clause that stands where the function's clauses stand writes it ([`matches::Skeleton::written`]).
    /// A likely cause, which the scope checker puts after what the operator parser has found: where it has a sequence resolved (`Scoper::resolve_seq`), and where it comes back from a λ, `let` or
    /// a limit that a task met, with its figures
    /// A line after what was found: the `use` lines with which the terms read back as they are shown.
    /// a line that the message advises to add to the file
    /// A line under the refusal of a `first_of`, on another of its calls, which stopped at a bound of its own: at this count, if it is one of `grind`'s (`too_deep`: at the depth of a case split).
    /// a metavariable's name as the message shows it
    /// a module that bars a path of the text, and why the file cannot have it
    /// A module that bars a path, and why ([`crate::message::Part::NotHad`]).
    /// A name that Rust code spells out: of a part of a library that a tactic's code is written against, say. It has no whole name: the code knows the item by this name alone.
    /// a name, a blank, a tuple: it stands anywhere as it is
    /// A note in brackets after a syntax error (`Parser::err_in` and its like).
    /// a parameter of the type on which one function of a `mutual` block recurses (11.9)
    /// a part of an operator's name
    /// A part that stands by itself: it closes the string in hand, and joins nothing.
    /// A piece of an imported syntax: `piece` picks it (`ImportedSyntax::open`, say).
    /// a piece of syntax, as a declaration in Rust spells it
    /// a place in the text, or a host's ticket, that the words do not print
    /// a place that the words print, with its line and column
    /// A reserved word or sign, in its spelling.
    /// A reserved word or sign, in its spelling. (Each has one.)
    /// a sentence that a tactic gave in words alone
    /// a syntax that a file's header imports
    /// a term is not of the type that the tactic needs it to have
    /// A term's print as a piece of a spelling that the sentence proposes: text in the string in hand, as the author's own text is, and no part of its own.
    /// A thing of antt's own syntax that the sentence names in passing ([`crate::message::Part::Notion`]).
    /// A trial run of the declaration with these definitions added to its `unfolding` line was refused no more. So each hint of the matter that advises to unfold all of them, and
    /// A trial run with more unfolded got past the refusal. Only the hint on native operations is taken out.
    /// a whole number that may be negative, or wider than 64 bits: a value in a tactic's arithmetic
    /// All its parts are written: the whole.
    /// an earlier tube, face or part of the same
    /// An entry of its list, or the equation that it was given, cannot be used.
    /// an error of the operating system's, in its own words (`std::io::Error`); converted when such an error gets a type of its own, with the loader
    /// and do not once every implicit argument is written, BOTH are replaced by those fuller prints; else neither is. So whoever has kept a copy of one of them, or its part, from before this
    /// and is the last thing there: what the sentence advises next is joined to it
    /// and the last of the term's print ([`crate::names::brace_pair`]).
    /// anew after its run keeps its name.
    /// another message, whole
    /// antt's own print of it, for a host too: the term's text, cut for one that is clipped; for one that could not be written out, the words that stand in its place. A
    /// anything else is not kept.
    /// as `Whole`, and the sentence shows these very terms ([`Added::LongSidesAreShownComputed`]), so the clause is left to the plain reading
    /// As a clause's left-hand side is written where the function's clauses stand, so that it can be pasted there: `f (suc n) _`, `suc m ≤? zero`, `(x) w`, `k { -n = suc _} t`. Of an `elim`
    /// as it is written where the message stands, ready to stand between backticks
    /// as the report writes it
    /// As the sentences have it, in brackets after the side.
    /// As the sentences have it: "the two types".
    /// at an implicit place: its binder
    /// at an implicit place: its binder
    /// before ([`crate::elab::error::ElabError::reclassed`]).
    /// by the plug-in's own reader, or in blame of it): another message's words, quoted in a sentence that blames the plug-in (`plugin::extent`, `fmt.rs`); converted with a finding of the
    /// by which steps a proof of `cc`'s went (which its note and its hover say too); converted with those
    /// call for everything else.
    /// call may hold another print than the finding does: tell them apart first.
    /// Computed as far as they go, the refusal's two sides mention no definition and no metavariable of a term (a level may be undetermined), and neither is stuck: nothing in them
    /// Conversion found the two sides different at a pair that no `unfolding` line can change.
    /// converted with `antt-text`
    /// converted with the rest of `session::limit_built`
    /// converted with the walk's places, which are strings
    /// data: the refusal's own are the sides as they are quoted. It is noted only where the clause is those terms' own print; where it is made of their texts, cut or with calls
    /// declared in the module at hand nor given a spelling by a `use` line, or if a variable or a `where`-bound function hides each such spelling.
    /// depth, for the text whose own scope is `scope`. [`crate::shaped!`] writes it for the types that it declares, field by field, so that no field is forgotten. The body that is provided is
    /// Does it to `message`: the audit's replay.
    /// each field of the variant, by its name, in the order in which they are declared
    /// each field of the variant, by its name, in the order in which they are declared
    /// each term is its side's normal form, whole, or the side as it is quoted ([`Computed::computed`])
    /// end can tell them apart. One piece of advice that has several clauses, or names alternatives, is one [`Wording::advice`]. Where nothing is advised yet the two are the same.
    /// English that holds nothing of antt's syntax, no backtick's worth of it, so that a front end with another syntax prints it as it stands: it closes the string in hand and makes a part of
    /// expression: the case's pattern, `suc n`. What the equations decided, and a variable with no name, is a blank; an implicit place at which a blank would stand is left out. (By a
    /// false of it.)
    /// finding's own. It speaks of antt's own print, so a front end that prints terms its own way leaves it out.
    /// FOR [`crate::message::Message::spell_the_imports`] ALONE, which says why a line is spelled late. Spells each `use` line, and each refusal of a path, that the datum holds at whatever
    /// FOR [`crate::tactic::At::found`] AND ITS SECOND FORM, AND FOR WHAT ANTT ITSELF FINDS OF A CALL ([`any_tactic`]): no other crate can make this arm.
    /// FOR [`Matter::of_a_tactic`] ALONE. Whose call it was is not known to the code that finds: the elaborator says it ([`ByATactic::in_the_call_of`]).
    /// FOR `elab/shows/tactic.rs` ALONE, as the next is (`tests::the_makers_of_declared_syntax_are_called_in_one_file`).
    /// FOR `Elab::quoted`, `quoted_as_kept` AND `parse/found.rs` ALONE (`tests::the_makers_of_a_datum_are_called_in_six_files`). `None`: what stands there was built by a host and stands in no text.
    /// FOR `Elab`'s MAKERS ALONE (`tests::the_makers_of_a_datum_are_called_in_six_files`).
    /// FOR `Elab`'s MAKERS, in `elab/mod.rs`, THE SCOPE CHECKER's, in `scope/found.rs`, AND THE SESSION's, in `session/words/found.rs`, ALONE: a test holds that no other file calls it
    /// FOR `No::in_words`'s ANSWER, in `elab/shows/tactic.rs`, ALONE.
    /// FOR `scope/found.rs` ALONE (`tests::the_makers_of_a_datum_are_called_in_six_files`).
    /// FOR `session/words/found.rs` ALONE (`tests::the_makers_of_a_datum_are_called_in_six_files`).
    /// for a datum that can hold neither.
    /// For a list of terms and their values: cut to 300 bytes if it is longer, so that one term does not push the rest past the end of the message. A shorter term stays a plain term,
    /// FOR THE LEXER'S MAKER, in `token/found.rs`, ALONE (`tests::the_makers_of_the_lexers_data_are_called_in_one_file`).
    /// FOR THE LEXER'S MAKER, in `token/found.rs`, ALONE (`tests::the_makers_of_the_lexers_data_are_called_in_one_file`).
    /// front of a mismatch whose sides are stuck on a definition that was refused.
    /// here since each stands inside a sentence of the loader's that is made of strings. That change is also to send `session/tree.rs`'s `text_of_a_part`, which says
    /// how to name what a nested action of a `do` statement gave, which is made of the action's text (`scope::how_to_name_what_it_gave`); converted with the scope checker's file
    /// if no other fits
    /// is left for an `unfolding` line to open.
    /// It as a part of a message: for a call that is handed what a refusal quotes.
    /// It built a term, and the kernel refuses that.
    /// It could not be written out.
    /// it is the sort of the pretypes, which has no name in the language
    /// It names an instance argument, which is written in `⦃ ⦄` where an implicit argument has braces.
    /// it searched, and found nothing
    /// It searched, and there is no proof, instance or occurrence.
    /// it stands over variables that are not at hand any more where the message is made
    /// It stopped at a bound: that is no finding that there is no proof. (The error is a refusal all the same: [`crate::elab::error::ElabError::at_a_limit`], which speaks of the run's limits, is
    /// it: so no sentence writes a brace by hand before a name. `instance`: in `⦃ ⦄`.
    /// its own, sorted as words ([`crate::message::Part::Words`]). For a sentence that was sorted so before it was converted: a conversion takes no sorting back. [`Self::words`] stays the
    /// its places flatten what is a value already, a `message::WhyNot`: a root that did not load (`load_roots`), and the import that cannot be had, which goes in with its name. They stay words
    /// its right-hand side
    /// leads the message's lines. Printed as one string the message reads as before: only the order of its lines changes.
    /// Long terms of a refusal are shown computed, as a hole's goal is, and a line says so. The matter holds them as they were stated.
    /// loop: [`matches::Skeleton`] is flat.)
    /// module's own name ([`NamedModule`]).
    /// name; `on_unfolding`: it says of definitions that they do not unfold where the refusal was made.
    /// no room for those, and none is dropped in silence.
    /// No text can name the item at the place: `spelled` is a mark, `‹out of reach …›`, and nothing can be written with it.
    /// nothing supplies a type that the tactic needs
    /// nothing there
    /// Nothing, not even a native operation, was found to stand between the two sides, and neither side failed to compute (a side with a hole counts as it stands). Only the hint on native operations is taken out.
    /// of a record's pattern, its labels; of a tuple, an empty list
    /// Of a refusal's two sides, one of them long, each that is much shorter when computed is shown so, as a hole's goal is, and a remark says so. A blank in it stays a blank. The clause in front on where
    /// of antt's.
    /// Of one type, and equal.
    /// Of what `Elab::show_val` and its like give: a term, a clipped term, or the words that stand for one. `None` of any other part: some callers of
    /// Of what a tactic hands over.
    /// Of which a sentence is to show at most `most` bytes. What could not be written out stays as it is: its words stand whole. (Clip this value, and not the `Part` that a printer gave:
    /// of which the sentence shows at most so many bytes
    /// or a value on an `open` line (`Scoper::or_what_is_in_the_way`).
    /// or the two sides of a comparison that waited ([`crate::elab::error::ElabError::beginning_with_where_they_differ`]). It brings no new datum: it is made of the two alone, which are the
    /// perhaps others, is borne out ([`reason::Clause::DoNotUnfold`], [`reason::Clause::WaitsOn`], [`reason::Clause::AbbreviationWithALine`], in any finding that holds a reason): it is no longer a hint that may not bear, and
    /// place) has no place in a string, and is a fault of antt's.
    /// plug-in's own codes. Nothing holds them apart from another plug-in's.)
    /// reader's that holds another message
    /// Says it. Pure and repeatable: it reads its own fields and nothing else, so that an audit can say it again and hold the result to what was printed.
    /// Says whose call it was, unless that is said already: an inner call's finding stays the inner call's.
    /// sentence goes on to give; its plain readings and the limits that it speaks of raising are the whole message's too. (What it found goes into what was found, also after [`Wording::advice`].)
    /// session makes it after the task, where it is much shorter than the type as stated and the quote has not given way to the same text. The line is antt's own print: a front end that prints terms its own way makes it from `computed`.
    /// session's refusals of a task's end
    /// set stands for there (`Elab::with_what_its_set_stands_for`).
    /// shown, the message stays marked.
    /// shows the eliminator.
    /// so many bytes of `whole`, its first, are the name of the module that declares the item; 0: not known
    /// something that a rewriting goes by is not determined yet
    /// Something that it goes by is not determined yet. Told by [`crate::tactic::At::told_anew`], which holds the elaborator's refusal and keeps the unknown that it names, so that the call can
    /// speaks of raising. A reader has them in the datum.
    /// tactic's; converted with the rest of `session::limit_built`
    /// that type stays as it is in every case ([`the_goal_names_what_is_matched_on`]).
    /// The advice after two types that differ in an instance argument which was looked up, and can be left to the types.
    /// The advice at a pattern that is a bare name and does not fit its place: the name is a constructor's, and a variable may have been meant.
    /// The advice at an end of a path constructor's type `x ≡ y`, which may itself be a path: it is a λ, a definition, or a constructor without its dimensions.
    /// The advice behind the refusal of a dotted name that may be meant for a module's whole path, where a line wants one kind of thing: a definition after `unfolding` or `unfold … in`, a record
    /// The advice, before any other, on a name that is not in scope: the `use` lines that would bring it ([`crate::session::tell_where_names_are`]).
    /// The aside on a mismatch in the motive of an `elim … as`, where the motive is a λ that binds no more names than the scrutinee's type has indices, and holds no `elim` ([`a_motive_binds_the_indices_first`]).
    /// The aside on a refusal in a clause, or in a case of an `elim`, that stands for several cases ([`in_the_case`]).
    /// The aside on a refusal in the body of a case of an `elim x [ … ]`, where `x` is a variable, no motive is written, and the type that the body is checked against names `x`: with no motive
    /// The call, or the goal that it stands at, is not of the form that the tactic takes.
    /// the cap of a composition
    /// The clause after a refusal of a tactic or of the compiler of matches, on what its terms show and the text cannot name there: variables, or the constant of an `unfold … in`.
    /// The clause as parts, with its edges: terms and places among them are data already.
    /// The clause in front on a side, computed, where [`Added::LongSidesAreShownComputed`] does not serve, as where the two would read alike. The clause is antt's own print.
    /// The clause in front on what the two sides compute to, which the session makes after the task (`report::the_one_pair`, `report::the_two_whole`). Its two terms are new
    /// The clause in front on where the refusal's two sides first differ as antt prints them: a mismatch's two types ([`crate::elab::error::ElabError::with_sides`]), or two values, two indices,
    /// The clause without `prefix`, if its first part is a string that begins with it ([`crate::message::Parts::strip_prefix`]).
    /// the comparison that a limit stopped: its two types, and two calls that it had gone on to compute (`session::Compared`; the terms are the error's `expected`, `actual` and `unfolded_first`);
    /// the comparisons that wait for a blank, as a report's `tried:` lines have them (`report::tried_lines`); converted with `report::ConstraintRef`, whose sides are strings
    /// the edit that decides a metavariable, "give it as `f {A = …}`" (`Elab::decided_by`); converted with the rest of `elab/mod.rs`
    /// The export's own name in its module, which an alias may hide here.
    /// the function or the constructor, and whether it may stand in operator form; none for a tuple, and for the one column of an `elim` expression
    /// The hint after a mismatch or a tactic's refusal in a signature, on the definitions that it may wait on and that no other hint names.
    /// the index that a constructor's target has
    /// the index that the expected type has
    /// the item's whole name, where antt knows which item is meant
    /// the kernel refuses what a rewriting built
    /// the kernel's sentence, quoted in a reason of the solver's; converted with the kernel's own words, last of all
    /// the kind of a refusal of the kernel's
    /// The kind of an error that is made of it: its home. (An error's kind is a field of its own, which later code may set otherwise:
    /// The kind that the error was of when its message was taken to be held. Where that is not the kind of the held message's own matter, the error had been classed otherwise
    /// the kind under which it was found
    /// the left side of a comparison as the solver recorded it, which may be either of the two that the text compares
    /// The limit's own sentence (`antt_text::words::in_words`), a string by itself. It calls the limit by its name, so the words speak of raising it, if it is one that whoever runs antt may set
    /// The line after a tactic's refusal that quotes a long type, or a long part of one, in which it has found nothing: that type computed, as a hole's goal is shown. The
    /// The line under a call's refusal on definitions in its terms and types that an `unfolding` line would open.
    /// The line under a refusal of `grind`, on hypotheses of which its first search took no instance. It is no advice: such a hypothesis is often idle.
    /// The line under a refusal of `search` whose last search, which takes a function apart, was wanted and not made: others read the term, or the goal may hold data.
    /// The line under a refusal of a call whose `steps n` is below the default, where a last try was due.
    /// The line under a refusal of a tactic that goes by the hypotheses, where the text around the call binds an explicit argument as `_`.
    /// The matter's hints on definitions that do not unfold, or that a type waits on, were taken out of the words again: all of them, or only the one on native operations, as `why` says.
    /// The message `held`, whole, where the sentence stands: what it found goes in here, part for part. What it advises is the whole message's advice, and leads any that this
    /// The message of `matter`: its English is made here and now.
    /// The module that declares it, by its whole name: so that nobody cuts `whole` at a dot. `None` of a name that antt has by its spelling alone, and of a
    /// The module that it is taken from: the paths of the groups around the item, joined by dots, less the delimiters of any escape. A `package.` right behind the `use` is no part of it.
    /// The name of its type and then itself, for a refusal that is kept (`crate::wire`).
    /// The one maker: of an error's kind and its message. [`crate::elab::error::ElabError::told_anew`] and [`crate::elab::error::ElabError::held`] make an error's message a finding's field by it; so does
    /// The part as it is, with no ticks.
    /// The refusal waits on native operations alone, and the note under it says what to do about those.
    /// The remark after a refusal of a tactic's run whose place is a set's name in a list of the call. It is about a member, whose name stands in no text: so the remark says what the
    /// The report's name for it.
    /// the right side of a comparison as the solver recorded it
    /// The same name, as that of an instance argument if `instance`.
    /// the same parameter at another function of the block
    /// The sentence in front of a call's refusal, on a blank or level that was left out outside the call and is still open: no tactic chooses it.
    /// The sentence in front of a declaration's first refusal, where such a run was refused no more and the refusal's own advice names no `unfolding` line.
    /// The sentence in front of a tactic's refusal, on an entry of its list that has a blank of which some fields are decided and others not.
    /// The sentence in front of a tactic's refusal, on the definitions that stand by their signatures under `--allow-holes` and whose bodies the declaration's check has asked for. Also in
    /// The sentence speaks of raising `limit`, which whoever runs antt may set ([`crate::message::Message::raising`]). It adds no word: a program that runs antt says by it how its
    /// The side was computed. Not so one that holds a hole or something undetermined, be it only a level: it is told as the refusal quotes it.
    /// the side, as the refusal's sentence shows it
    /// The spelling by which the author of the call could name there the declaration whose kernel name is `name`. `None` if it is neither
    /// the spelling, where it is not an end of `whole`
    /// the string in hand
    /// The tables of variants of what goes by the arm [`Matter::ByATactic`] and is antt's own: what antt itself finds of any call, and what the code of its own tactics finds, as far as
    /// The tactic gave words alone (`No::in_words`), so nothing says what sort of failure it is. An author should not state this of a finding; nothing stops one.
    /// The tactic that was called, by the name that the module which exports it has for it. It has no whole name: what elaboration may read of a row does not say which module declared it.
    /// The term as a refusal shows one that failed its check ([`crate::message::Part::of_a_term_that_failed_its_check`]).
    /// The term with each stuck eliminator shown as an eliminator, not as the call that the author wrote ([`crate::message::Part::plain`]).
    /// The text: empty for a shape with no place.
    /// the token at which a stretch of antt text inside a plug-in's syntax is to end
    /// the tube, the face or the part at the error's place, of what is written under `former`
    /// the two differ as printed is made anew, of the two as they are now shown. The matter holds them as they were stated.
    /// The two normal forms differ in one pair of parts alone, and the two terms are that pair. `places`: at how many places the sides have it.
    /// the two sides of a comparison as the solver recorded them, be they types or values
    /// The variant's name for a caller and for tools: unique over all homes and over what antt's own tactics find, and never renamed. (A plug-in's tactic: its author sees to that among the
    /// The variant's name for a caller and for tools: unique over all homes, and never renamed.
    /// The variant's name in Rust; of a struct, the type's. A finding's may change: what is promised of it is [`Found::code`]. A clause's form is shown by the report, hyphened, as
    /// The word that stands before the opener, as `quote` in `quote {◌}`.
    /// Their codes are unique among themselves and over all homes. A plug-in's codes are its author's affair: they may clash with another plug-in's.
    /// There is advice already, the sentence's own or a held message's: so [`crate::message::Message::advice`] will be `Some`.
    /// they are converted.
    /// two indices of a data type
    /// two types
    /// two values of one type
    /// user sets the limit.
    /// wait.
    /// what `antt-text` says of a quoted text, a numeral or a character that no text may hold, as a string (`quoted::Fault::why`, `Numeral::read`, `lexer::forbidden`, `forbidden_what`);
    /// What `clause` says by itself, as a string. It is for a NOTE, which is a string, and for asking whether two clauses say the same. It is no way to put words into a finding: a finding holds the clause's value, and says it by
    /// What `clause` says, part for part: for a clause that is put behind a message which is made already.
    /// What `says` says, as ONE string: for the three kinds of part that hold one. It may say words, names, quoted text, numbers and levels; a part that stands by itself (a term, a
    /// What `says` says, in braces, for text that is read back: `{a as b}`, and `{ … }` or `{ -x }` where a brace would otherwise be misread with what it touches
    /// what a held message brings beside its parts: its plain readings, and the limits that it speaks of raising
    /// what a metavariable stands for, where that was put into words when the metavariable was made (`meta::Origin`'s `what`; `LevelLegend::whose`); converted with the unifier's file
    /// what a plug-in said where it refused a use of its syntax at no place of the text, or what was said of a body that a plug-in gave to the formatter when that was read again (by antt's lexer,
    /// what a recursive call's own index is (the matches specification, 11.8)
    /// what a rewriting was given, or its goal, is no path
    /// what a search for occurrences left unsearched or untested: how many positions, of what shape and where, in the walk's words (`Skipped`);
    /// what a tactic was deciding when its call broke off, and what is told about that question (`Deciding::doing`, `about`); converted with the notes for a limit's refusal
    /// What a tactic's own code found, if that is what this is.
    /// what a task was deciding when a limit stopped it, and what is told about that question (`Deciding::doing`, `about`): the clause compiler's question, the examination of a signature's, a
    /// what a type requires on a face
    /// what an internal check of antt's said when it failed and stopped a task (`TaskStopped::Bug`): a panic's words; converted when what stops a task gets a type of its own, with the
    /// What follows is advice that may not bear on what was found ([`crate::message::Message::advise_perhaps`]).
    /// What follows is one more piece of advice, joined to what is advised already as [`crate::message::Message::advise`] joins. It is for things to do that each stand by themselves, as one for each row of a list, so that a front
    /// What follows is what to write instead.
    /// what is checked against an extension type's boundary
    /// what is told of it: see [`Told`]
    /// what is wrong with the native extensions that a project file names (`session::natives_of`, a public function that gives a sentence); converted with that function's answer
    /// what it would have to do is not supported yet
    /// What it would have to do is not supported yet.
    /// what makes a solution a pretype, in the unifier's words (`UnifyError::SolutionPretype`'s `hint`); converted with the unifier's file
    /// what must be determined before the kernel is asked about it: "the goal", "this clause's body"
    /// What sort of failure it is.
    /// what the induction hypothesis has there
    /// What the message `held` FOUND, part for part, where the sentence stands, and nothing else of it: for a sentence that quotes another refusal in passing, as `search` quotes what
    /// what the place asks for
    /// what the text has
    /// What was found, as the enum of the code that found it. `None`: it is of another type. (antt's tactics share code: what `rw` fails on may be of `simp`'s file.)
    /// What was found, for whoever does not know its type: its code, its kind, its fields by name ([`Shaped::fields`]).
    /// what was to be rewritten has no instance of the equation's side
    /// what was to be rewritten is a pretype
    /// where the occurrences stand that a search found, and what was unfolded to reach each; converted with the walk's places
    /// where the spelling is an end of `whole`: the byte of `whole` at which it begins
    /// Whether the type is an enum, which has forms, be it one so far: not so a struct, of which the report writes no `"form"`.
    /// which can be told beside what it computes to.
    /// Which match it refuses, if it is a refusal from the compiler of matches (the matches specification, 18.2), so that no caller has to tell this from the first letters of its code.
    /// why a module cannot be had
    /// why a module's name is not usable (`project::Project::usable_module`, which gives a sentence); converted with `project.rs`
    /// Why a module, or what was written of it, cannot be had or used, in the words of whoever loads it (`session.rs`'s graph, `artifact.rs`, a host's resolver); converted with the loader. Two of
    /// why a sort has no derived definition (`Elab::underived`); converted with the rest of `elab/mod.rs`
    /// why a text is no module, in the words of a host's own resolver (`ide::ResolverFor`, a public type whose answer is a sentence); they stay the host's words until that type gives more
    /// why the built-in prelude, or a built-in module, did not elaborate: another error's words, or a sentence of `session::prelude`'s own; converted with `prelude`
    /// why what governs a file could not be found out (`project::Project::locate`, which gives a sentence); converted with `project.rs`
    /// writing it out takes more than `elab::SHOWN_STEPS` steps
    ];
    Absent,
    advice: Vec<crate::message::Part>,
    advised_by_what_is_held: bool,
    advising: bool,
    AGuessWasHeldBack,
    ALibraryHasTheName {
    AMotiveBindsTheIndicesFirst {
    AnArgumentIsBoundAsABlank,
    AnEntryLeavesFieldsOpen { entry: Quoted },
    AnInstanceWasLookedUp { binder: NamedItem, head: NamedItem },
    AnotherCallGaveUp { called: NamedItem, count: Option<crate::elab::forms::grind::told::Count>, too_deep: bool },
    APathOfPathsIsASquare { declared: NamedItem },
    APretype,
    ATrialBoreTheHintOut {
    ATrialPassed,
    BoundaryMismatch => boundary_mismatch,
    BoundMet,
    by: &mut dyn Makes,
    by: &mut dyn Makes,
    ByTheSentence,
    CallIllFormed,
    CannotInfer => cannot_infer,
    CannotInfer,
    carried::<crate::elab::error::ElabError>();
    carried::<crate::message::Message>();
    carried::<Matter>();
    ClauseNotConfirmed => clause_not_confirmed,
    Clipped(std::sync::Arc<antt_text::show::Term>, u32),
    close: Box<str>,
    code: &str,
    const fn carried<T: Send + Sync + std::panic::UnwindSafe + std::panic::RefUnwindSafe>() {}
    const fn same(one: &[u8], other: &[u8]) -> bool {
    ConstructorArity => constructor_arity,
    ConstructorOfWrongType => constructor_of_wrong_type,
    crate::message::antt_syntax::parts(&to.done().0)
    Declared(DeclaredSyntax),
    DependsOnUnadmitted => depends_on_unadmitted,
    EarlierPartOf { former: crate::matter::clauses::Former },
    EndingToken(&'a EndingToken),
    EntryUnusable,
    enum NotWritten {
    enum Outstanding {
    enum ShownTerm {
    Expected,
    ExpectedDataType => expected_data_type,
    ExpectedFunctionType => expected_function_type,
    ExpectedRecord => expected_record,
    ExpectedType => expected_type,
    export: Box<str>,
    fields: &[(String, Part)],
    fields: &[(String, Part)],
    Flag(bool),
    fn advises(&self) -> bool {
    fn boxed(&self) -> Box<dyn OfATactic>;
    fn can_write(&self, name: &str) -> Option<String>;
    fn class(&self) -> Class;
    fn clone(&self) -> ByATactic {
    fn close_the_string(&mut self) {
    fn closed(self) -> Written<'s> {
    fn code(&self) -> &'static str;
    fn data(&self) -> Data<'_> {
    fn data(&self) -> Data<'_> {
    fn data(&self) -> Data<'_> {
    fn data(&self) -> Data<'_> {
    fn data(&self) -> Data<'_> {
    fn data(&self) -> Data<'_> {
    fn data(&self) -> Data<'_> {
    fn data(&self) -> Data<'_> {
    fn data(&self) -> Data<'_> {
    fn data(&self) -> Data<'_> {
    fn data(&self) -> Data<'_> {
    fn data(&self) -> Data<'_> {
    fn data(&self) -> Data<'_> {
    fn data(&self) -> Data<'_> {
    fn data(&self) -> Data<'_> {
    fn data(&self) -> Data<'_> {
    fn data(&self) -> Data<'_> {
    fn data(&self) -> Data<'_> {
    fn data(&self) -> Data<'_> {
    fn data(&self) -> Data<'_> {
    fn data(&self) -> Data<'_> {
    fn data(&self) -> Data<'_> {
    fn data(&self) -> Data<'_> {
    fn data(&self) -> Data<'_> {
    fn data(&self) -> Data<'_> {
    fn data(&self) -> Data<'_> {
    fn data(&self) -> Data<'_> {
    fn data(&self) -> Data<'_> {
    fn data(&self) -> Data<'_> {
    fn data(&self) -> Data<'_> {
    fn data(&self) -> Data<'_>;
    fn eq(&self, other: &ByATactic) -> bool {
    fn fields(&self, each: &mut dyn FnMut(&'static str, &dyn Datum));
    fn has_forms(&self) -> bool {
    fn in_one_string(says: impl FnOnce(&mut Wording)) -> String {
    fn kind(&self) -> crate::elab::error::ElabErrorKind;
    fn lacks(&mut self, field: &'static str);
    fn made(&mut self, part: &Part, wanted: std::any::TypeId) -> Option<Box<dyn std::any::Any>>;
    fn of(finding: impl OfATactic) -> ByATactic {
    fn of_a_reserved_word(word: crate::token::Rw) -> DeclaredSyntax {
    fn of_part(_part: &Part, _by: &mut dyn Makes) -> Option<Self>
    fn of_part(part: &Part, _: &mut dyn Makes) -> Option<Self> {
    fn of_part(part: &Part, _: &mut dyn Makes) -> Option<Self> {
    fn of_part(part: &Part, _: &mut dyn Makes) -> Option<Self> {
    fn of_part(part: &Part, _: &mut dyn Makes) -> Option<Self> {
    fn of_part(part: &Part, _: &mut dyn Makes) -> Option<Self> {
    fn of_part(part: &Part, _: &mut dyn Makes) -> Option<Self> {
    fn of_part(part: &Part, by: &mut dyn Makes) -> Option<Self> {
    fn of_part(part: &Part, by: &mut dyn Makes) -> Option<Self> {
    fn of_part(part: &Part, by: &mut dyn Makes) -> Option<Self> {
    fn of_part(part: &Part, by: &mut dyn Makes) -> Option<Self> {
    fn of_part(part: &Part, by: &mut dyn Makes) -> Option<Self> {
    fn of_part(part: &Part, by: &mut dyn Makes) -> Option<Self> {
    fn of_part(part: &Part, by: &mut dyn Makes) -> Option<Self> {
    fn of_part(part: &Part, by: &mut dyn Makes) -> Option<Self> {
    fn of_part(part: &Part, by: &mut dyn Makes) -> Option<Self> {
    fn of_part(part: &Part, by: &mut dyn Makes) -> Option<Self> {
    fn part(&mut self, part: crate::message::Part) -> &mut Wording {
    fn put(&mut self, part: crate::message::Part) {
    fn put(&self, to: &mut crate::wire::Out) -> Option<()> {
    fn put_named(&self, _to: &mut crate::wire::Out) -> Option<()> {
    fn same_as(&self, other: &dyn OfATactic) -> bool;
    fn spell_the_imports<'s>(&mut self, _scope: &dyn Fn() -> &'s crate::message::OwnScope) {}
    fn spell_the_imports<'s>(&mut self, scope: &dyn Fn() -> &'s crate::message::OwnScope) {
    fn spell_the_imports<'s>(&mut self, scope: &dyn Fn() -> &'s crate::message::OwnScope) {
    fn spell_the_imports<'s>(&mut self, scope: &dyn Fn() -> &'s crate::message::OwnScope) {
    fn spell_the_imports<'s>(&mut self, scope: &dyn Fn() -> &'s crate::message::OwnScope) {
    fn spell_the_imports<'s>(&mut self, scope: &dyn Fn() -> &'s crate::message::OwnScope) {
    fn spell_the_imports<'s>(&mut self, scope: &dyn Fn() -> &'s crate::message::OwnScope) {
    fn spell_the_imports<'s>(&mut self, scope: &dyn Fn() -> &'s crate::message::OwnScope) {
    fn spell_the_imports<'s>(&mut self, scope: &dyn Fn() -> &'s crate::message::OwnScope) {
    fn take(from: &mut crate::wire::In<'_>) -> Option<ByATactic> {
    fn variant(&self) -> &'static str;
    fn word(&self, to: &mut Wording) {
    fn word(&self, to: &mut Wording);
    fn words(self) -> &'static str {
    for term in terms {
    form: Shape,
    format!(
    format!(
    format!("{} `{text}` ({is})", crate::report::AS_A_GOAL)
    Found
    Found,
    found: &crate::message::Part,
    found: Box<dyn OfATactic>,
    found: Vec<crate::message::Part>,
    head: Option<(&'s NamedItem, bool)>,
    Held(&'a HeldMessage),
    HintInPlaceOfAReason,
    HintsOnUnfoldingDropped { why: WhyDropped },
    HowAProofOfCcWent,
    HowToNameWhatAnActionGave,
    HypothesesHadNoInstance { hypotheses: Vec<Quoted> },
    if !crate::fixity::is_operator_name(operator)
    if it.is_none() {
    implicit: Option<&'s NamedItem>,
    implicit: Option<&'s NamedItem>,
    ImplicitNotDetermined => implicit_not_determined,
    ImplicitRequired => implicit_required,
    Import(&'a crate::message::Import),
    ImportRefused(&'a crate::message::ImportRefused),
    IndexEquationNotSolved => index_equation_not_solved,
    Indices,
    InOneOfTheCasesCovered {
    instance: bool,
    Internal => internal,
    it
    ItsVariablesAreGone,
    joins_what_is_held: bool,
    KernelRefusedWhatWasBuilt,
    KernelRejected => kernel_rejected,
    KernelsKind(antt_terms::ErrorKind),
    LastTriesWereLeftOut,
    Layout => layout,
    Left,
    left: u32,
    LeftHandSide,
    let (has, names) = match indices {
    let clause = |found: &str, required: &str| {
    let form = variants.iter().find(|it| it.0 == code)?.1;
    let it = T::of_part(part, by);
    let mut holes = holes.iter();
    let mut to = Wording::default();
    let part = computed.part();
    let part = fields
    let plain = clause(&found.print().into_text(), &required.print().into_text());
    let shown = clause(&spelled(found), &spelled(required));
    let spelled = |part| crate::message::antt_syntax::part(part).into_owned();
    let text = crate::message::antt_syntax::part(&part);
    let words: Vec<&str> = atoms::pieces(operator)
    Level(&'a ShownLevel),
    LevelTooLarge => level_too_large,
    Limit(crate::elab::error::Limit),
    LimitMet(crate::elab::error::LimitMet),
    LongSidesAreShownComputed {
    LongTermsAreShownComputed { terms: Vec<ShownComputed> },
    Many(Vec<&'a dyn Datum>),
    match part {
    message.begin_as_printed(shown, plain);
    message: &mut crate::message::Message,
    Meta(&'a MetaName),
    MissingCases => missing_cases,
    module: Box<str>,
    module: u32,
    Name(&'a NamedItem),
    name: &'static str,
    NamePart(&'a NamePart),
    NamesAsWithTheseLines { lines: Vec<crate::message::Import> },
    NestedRecursion => nested_recursion,
    NoLineCanHelp,
    NoModule => no_module,
    NoProofFound => no_proof_found,
    NoProofFound => no_proof_found,
    NoProofFound,
    NotASignature => not_a_signature,
    NotDeterminedYet,
    NotedByTheParser { note: crate::matter::parse::Note },
    NotedByTheScopeChecker { note: crate::matter::scope::Note },
    NotExactSplit => not_exact_split,
    NotHad(&'a crate::message::NotHad),
    NothingFound,
    NothingStandsBetween,
    NothingWaits,
    NotSaid,
    NotStrictlyPositive => not_strictly_positive,
    NotStructural => not_structural,
    NotWritten(NotWritten),
    NotYet(&'a NotYet),
    NotYetSupported => not_yet_supported,
    NotYetSupported,
    NotYetSupported,
    Number(u64),
    NumeralTooLarge => numeral_too_large,
    OfAnotherMember,
    OfAWholePath { path: Box<crate::matter::scope::WholePath> },
    OfOneMember,
    OfTheCall,
    OfTheConstructor,
    OfTheExpectedType,
    OfTheHypothesis,
    open: Box<str>,
    Operator,
    out_of_reach: bool,
    OverlappingClauses => overlapping_clauses,
    Parse => parse,
    parts: crate::message::Parts,
    parts: Vec<Written<'s>>,
    Path(&'a FilePath),
    perhaps: bool,
    Place(crate::message::Place),
    plainly: Vec<(String, String)>,
    Prefix,
    pub computed: bool,
    pub computed: ShownTerm,
    pub const fn kind(self) -> crate::elab::error::ElabErrorKind {
    pub const OF_ANTTS_OWN_TACTICS: &'static [Variants] = &[
    pub fn advice(&mut self) -> &mut Wording {
    pub fn advice_that_may_not_bear(&mut self) -> &mut Wording {
    pub fn as_a<T: OfATactic>(&self) -> Option<&T> {
    pub fn as_code_spells_it(name: &'static str) -> NamedItem {
    pub fn as_printed(&mut self, says: impl FnOnce(&mut Wording)) -> &mut Wording {
    pub fn as_str(&self) -> &str {
    pub fn as_str(&self) -> &str {
    pub fn braced(&mut self, item: &NamedItem) -> &mut Wording {
    pub fn braced_blank(&mut self, item: &NamedItem) -> &mut Wording {
    pub fn braced_given(&mut self, item: &NamedItem) -> &mut Wording {
    pub fn braced_given_as(&mut self, item: &NamedItem, term: &ShownTerm) -> &mut Wording {
    pub fn braced_quoted(&mut self, text: &Quoted, instance: bool) -> &mut Wording {
    pub fn braced_quoted_given(&mut self, text: &Quoted, instance: bool) -> &mut Wording {
    pub fn by_a_tactic(&self) -> Option<&ByATactic> {
    pub fn class(&self) -> Class {
    pub fn clause(&mut self, clause: &dyn Worded) -> &mut Wording {
    pub fn clipped(self, most: u32) -> ShownTerm {
    pub fn close(&self) -> &str {
    pub fn code(&self) -> &'static str {
    pub fn code_point(&mut self, code_point: u32) -> &mut Wording {
    pub fn declared(&mut self, syntax: &DeclaredSyntax) -> &mut Wording {
    pub fn ending_token(&mut self, token: &EndingToken) -> &mut Wording {
    pub fn english(&mut self, says: impl FnOnce(&mut Wording)) -> &mut Wording {
    pub fn export(&self) -> &str {
    pub fn fields(&self, each: &mut dyn FnMut(&'static str, &dyn Datum)) {
    pub fn finding(&self) -> &dyn OfATactic {
    pub fn further_advice(&mut self) -> &mut Wording {
    pub fn held(&mut self, held: &HeldMessage) -> &mut Wording {
    pub fn import(&mut self, line: &crate::message::Import) -> &mut Wording {
    pub fn in_a_list_of_values(self) -> ShownTerm {
    pub fn in_braces(&mut self, says: impl FnOnce(&mut Wording)) -> &mut Wording {
    pub fn in_brackets_of(
    pub fn is_instance(&self) -> bool {
    pub fn is_out_of_reach(&self) -> bool {
    pub fn kind(&self) -> &crate::elab::error::ElabErrorKind {
    pub fn kind(&self) -> crate::elab::error::ElabErrorKind {
    pub fn left_hand_side(&mut self, skeleton: &matches::Skeleton) -> &mut Wording {
    pub fn level(&mut self, level: &ShownLevel) -> &mut Wording {
    pub fn limit_met(&mut self, met: crate::elab::error::LimitMet) -> &mut Wording {
    pub fn list<T>(
    pub fn may_do(
    pub fn may_do_about_natives(&mut self, says: impl FnOnce(&mut Wording)) -> &mut Wording {
    pub fn message(&self) -> &crate::message::Message {
    pub fn meta(&mut self, name: &MetaName) -> &mut Wording {
    pub fn module(&self) -> &str {
    pub fn module(&self) -> Option<&str> {
    pub fn name(&mut self, item: &NamedItem) -> &mut Wording {
    pub fn name(self) -> &'static str {
    pub fn name(self) -> &'static str {
    pub fn name_part(&mut self, part: &NamePart) -> &mut Wording {
    pub fn not_had(&mut self, bars: &crate::message::NotHad) -> &mut Wording {
    pub fn not_yet(&mut self, clause: &NotYet) -> &mut Wording {
    pub fn notion(&mut self, notion: crate::message::Notion) -> &mut Wording {
    pub fn number(&mut self, n: u64) -> &mut Wording {
    pub fn of(matter: impl Into<Matter>) -> crate::message::Message {
    pub fn of_a_clause_alone(clause: &dyn Worded) -> String {
    pub fn of_a_match(&self) -> Option<&matches::Of> {
    pub fn of_a_term_that_failed_its_check(self) -> ShownTerm {
    pub fn of_our_tactics(what: Outstanding, parts: crate::message::Parts) -> NotYet {
    pub fn of_syntax(
    pub fn open(&self) -> &str {
    pub fn other<T: 'static>(&mut self, part: &Part) -> Option<T> {
    pub fn part(&self) -> crate::message::Part {
    pub fn parts(&self) -> &[crate::message::Part] {
    pub fn path(&mut self, file: &FilePath) -> &mut Wording {
    pub fn place(&mut self, place: crate::message::Place) -> &mut Wording {
    pub fn plain(self) -> ShownTerm {
    pub fn print(&self) -> crate::message::Print {
    pub fn print_of(&mut self, term: &ShownTerm) -> &mut Wording {
    pub fn quoted(&mut self, text: &Quoted) -> &mut Wording {
    pub fn refused_import(&mut self, why: &crate::message::ImportRefused) -> &mut Wording {
    pub fn signed(&mut self, n: i128) -> &mut Wording {
    pub fn speaks_of_raising(&mut self, limit: crate::message::RunLimit) -> &mut Wording {
    pub fn spelled(&self) -> &str {
    pub fn tactic(&self) -> Option<&NamedItem> {
    pub fn tell_apart(
    pub fn term(&mut self, term: &ShownTerm) -> &mut Wording {
    pub fn text(&self) -> &'static str {
    pub fn text(&self) -> &str {
    pub fn text(&self) -> &str {
    pub fn text(&self) -> &str {
    pub fn text(&self) -> &str {
    pub fn text(&self) -> Option<&str> {
    pub fn to_do(&mut self, says: impl FnOnce(&mut Wording)) -> &mut Wording {
    pub fn what(&self) -> Outstanding {
    pub fn what_it_found(&mut self, held: &HeldMessage) -> &mut Wording {
    pub fn whole(&self) -> Option<&str> {
    pub fn word(&mut self, word: crate::token::Rw) -> &mut Wording {
    pub fn word(&self) -> Option<&str> {
    pub fn words(&mut self, english: &'static str) -> &mut Wording {
    pub fn words_of_a_tactic(&mut self, said: &WordsOfATactic) -> &mut Wording {
    pub fn written(&self) -> String {
    pub is: SideIs,
    pub is: SideIs,
    pub stated: ShownTerm,
    pub term: ShownTerm,
    pub term: ShownTerm,
    pub(crate) fn apply(&self, message: &mut crate::message::Message) {
    pub(crate) fn as_printed(text: String) -> ShownLevel {
    pub(crate) fn done(
    pub(crate) fn in_the_call_of(&mut self, tactic: impl FnOnce() -> NamedItem) {
    pub(crate) fn is_empty(&self) -> bool {
    pub(crate) fn made(
    pub(crate) fn name_in_a_list(&mut self, item: &NamedItem) -> &mut Wording {
    pub(crate) fn of(
    pub(crate) fn of(import: &crate::token::SyntaxImport) -> ImportedSyntax {
    pub(crate) fn of(is: SideIs, term: ShownTerm, computed: bool) -> Computed {
    pub(crate) fn of(part: &crate::message::Part) -> ShownTerm {
    pub(crate) fn of(part: &str) -> NamePart {
    pub(crate) fn of(path: &std::path::Path) -> FilePath {
    pub(crate) fn of(until: &str) -> EndingToken {
    pub(crate) fn of(what: Outstanding, parts: crate::message::Parts) -> NotYet {
    pub(crate) fn of_a_shape(shape: &crate::tactic::Shape) -> DeclaredSyntax {
    pub(crate) fn of_a_tactic(finding: impl OfATactic) -> Matter {
    pub(crate) fn of_an_instance(mut self, instance: bool) -> NamedItem {
    pub(crate) fn of_an_option(option: &crate::tactic::Opt) -> DeclaredSyntax {
    pub(crate) fn of_the_source(text: Option<String>) -> Quoted {
    pub(crate) fn said(words: String) -> WordsOfATactic {
    pub(crate) fn said_by(clause: &dyn Worded) -> crate::message::Parts {
    pub(crate) fn sharing(
    pub(crate) fn shown_as(name: String) -> MetaName {
    pub(crate) fn try_of(part: &crate::message::Part) -> Option<ShownTerm> {
    pub(crate) fn what_a_signature_may_wait_on(named: Vec<NamedItem>) -> Added {
    pub(crate) fn without_prefix(&self, prefix: &str) -> Option<NotYet> {
    pub(crate) fn words(&self) -> &'static str {
    pub(crate) fn words(&self) -> &'static str {
    pub(crate) fn written_naming<'n>(&self, name: &dyn Fn(usize) -> Option<&'n str>) -> String {
    Quoted(&'a Quoted),
    raising: [bool; 2],
    Required,
    required: &crate::message::Part,
    ResourceLimit => resource_limit,
    RewriteIntoPretype => rewrite_into_pretype,
    RewriteIntoPretype => rewrite_into_pretype,
    RewriteIntoPretype,
    RewriteMotiveIllTyped => rewrite_motive_ill_typed,
    RewriteMotiveIllTyped => rewrite_motive_ill_typed,
    RewriteMotiveIllTyped,
    RewriteNeedsPath => rewrite_needs_path,
    RewriteNeedsPath,
    RewriteNoOccurrence => rewrite_no_occurrence,
    RewriteNoOccurrence,
    RewriteUndetermined => rewrite_undetermined,
    RewriteUndetermined => rewrite_undetermined,
    RewriteUndetermined,
    Right,
    RightHandSide,
    Scope => scope,
    ScrutineeInCase => scrutinee_in_case,
    SealedHere { definitions: Vec<NamedItem> },
    SentenceOfTheKernel,
    Shaped(&'a dyn Shaped),
    Sides,
    Signed(i128),
    Some(words.join(" "))
    Span(crate::span::Span),
    spelled: Option<Box<str>>,
    spelled_from: u32,
    Syntax(&'a ImportedSyntax),
    T::of_part(&Part::Form(form.into(), fields.to_vec()), by)
    tactic: Option<NamedItem>,
    TacticRefused => tactic_refused,
    TacticRefused => tactic_refused,
    TacticRefused,
    Term(&'a ShownTerm),
    Term(std::sync::Arc<antt_text::show::Term>),
    text: String,
    text: String,
    TheCallCouldNotComputeWith {
    TheCap,
    TheComparisonThatALimitStopped,
    TheGoalNamesWhatIsMatchedOn {
    TheLineOfATrialThatPassed {
    TheNameIsAConstructor { name: NamedItem },
    TheNoteSaysWhatToDo,
    TheOnePair { places: usize },
    ThisPartOf { former: crate::matter::clauses::Former },
    to.words("(A name or `_` on the left covers several cases, and this text is checked in each. This is the case `")
    to.words(match unnamed_parts {
    TooManySteps,
    tuple: Option<&'s [NamedItem]>,
    TypeMismatch => type_mismatch,
    TypeMismatch,
    Types,
    UnreachableClause => unreachable_clause,
    Unsupported => unsupported,
    use antt_text::atoms::{self, Piece};
    Values,
    variants: Variants,
    what: Outstanding,
    WhatALongSideComputesTo { is: SideIs, computed: ShownTerm },
    WhatAMetavariableStandsFor,
    WhatAnInternalCheckSaid,
    WhatAnttTextSays,
    WhatASearchLeftUnsearched,
    WhatASignatureMayWaitOn { said: crate::matter::reason::Reason },
    WhatATacticWasDeciding,
    WhatATaskWasDeciding,
    WhatDecidesAMetavariable,
    WhatIsToBeDetermined,
    WhatIsWrongWithTheNativeExtensionsNamed,
    WhatMakesItAPretype,
    WhatMeetsABoundary,
    WhatNoTacticChooses {
    WhatShortTermsComputeTo { terms: Vec<ShownComputed> },
    WhatTheSetStandsFor {
    WhatTheSystemSaid,
    WhatTheTextCannotName { said: crate::matter::reason::Reason },
    WhatTheyCompute {
    WhatWasSaidOfAUseOfASyntax,
    WhatWasSearchedComputesTo { computed: ShownTerm },
    WhatWasTriedForABlank,
    where
    WhereOccurrencesStand,
    WhereTheSidesDiffer {
    WhereTheSidesDifferFurtherOn {
    WhereTheValuesDiffer {
    Whole,
    Whole,
    whole: Option<std::sync::Arc<str>>,
    WhyAHostSaysThatATextIsNoModule,
    WhyAModuleNameIsNotUsable,
    WhyAProjectFileCannotBeUsed,
    WhyNothingIsDerived,
    WhyOfTheLoader,
    WhyThePreludeFailed,
    word: Option<Box<str>>,
    WordsOfATactic(&'a WordsOfATactic),
    {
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
    });
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
#[cfg(test)]
#[derive(Clone, Copy, PartialEq)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, PartialEq, Eq, Debug)]
#[derive(Clone, PartialEq, Eq, Debug)]
#[derive(Clone, PartialEq, Eq, Debug)]
#[derive(Clone, PartialEq, Eq, Debug)]
#[derive(Clone, PartialEq, Eq, Debug)]
#[derive(Clone, PartialEq, Eq, Debug)]
#[derive(Clone, PartialEq, Eq, Debug)]
#[derive(Clone, PartialEq, Eq, Debug)]
#[derive(Clone, PartialEq, Eq, Debug)]
#[derive(Clone, PartialEq, Eq, Debug)]
#[derive(Clone, PartialEq, Eq, Debug)]
#[derive(Clone, PartialEq, Eq, Debug)]
#[derive(Debug)]
#[derive(Default)]
#[doc(hidden)]
#[doc(hidden)]
#[doc(hidden)]
#[macro_export]
#[non_exhaustive]
#[non_exhaustive]
#[non_exhaustive]
#[non_exhaustive]
#[non_exhaustive]
#[non_exhaustive]
) -> Option<T> {
) -> Option<T> {
) {
);
);
);
)];
// (A field holds the word itself, so that a Rust caller matches on it; the report writes its spelling.)
// (antt carries errors between threads and across `catch_unwind`: a `Box<dyn OfATactic>` has these four only because the trait asks them of every tactic's enum)
// (Every kind of `ElabErrorKind`, in its order: the compiler holds it, by the match that `homes!` writes. `KernelRejected`'s kind holds the kernel's own: in its home each variant names
// ---------------------------------------------------------------- a left-hand side, to be pasted
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// which, by a form of `shaped!` of its own.)
//!
//!
//!
//!
//! ([`Matter::ByATactic`]): a tactic may be a plug-in's, so its findings are declared in its own crate, and antt's own tactics declare theirs as a plug-in would.
//! ([`Matter::code`]), its fields' names and their types.
//! ([`Worded::word`]), into the parts that every reader of a [`crate::message::Message`] goes by. So a place that is converted prints what it printed, and a reader that
//! (`tests::only_matter_rs_says_what_a_datum_is`) holds that none of those files says what is one, or names a `String` or a handle. Neither the look nor that test sees
//! **A variant is drawn from what antt KNEW, not from what the sentence prints.**
//! **A variant's home is WHAT WENT WRONG, not the source file that found it**: one module here for each kind of error, with that kind's enum of findings and ALL their words.
//! A message has a ROOT, its [`Matter`]: what was found, made where it was found. The English is made of it at once, by the one function that makes it
//! converted and what proves it: docs/elaborator/messages-as-data.md).
//! files below declare their types through [`crate::shaped!`], where that look sees nothing. There each field's type must be a [`Datum`], and a test
//! NO `use` AT THE HEAD OF THIS FILE, and whole paths in its types: `evacuate.rs` holds by a look at the text that no type here can come to hold a term handle. The
//! There a public name does hang on the file that finds (`elab::forms::grw::Finding`). What a caller is promised of a variant is its CODE
//! wants the data asks [`crate::message::Message::matter`]. `None` there: the place that made the message is not converted yet.
//! What antt has to say, as data: a value of an enum, with typed fields and no sentence (how a place is
//! what stands behind a `Box<dyn OfATactic>`: it is declared in a tactic's own crate, which should leave it to `shaped!` to say what a datum is. Nothing checks that: plug-ins are trusted.
//! Whoever matches on an error's kind today refines that match, and nothing public hangs on where antt's code lies. THE ONE EXCEPTION is what a tactic's code finds
///
///
///
///
///
///
///
///         to.words("nothing");
///     /// Nothing.
///     fn word(&self, to: &mut antt_elab::matter::Wording) {
///     Nothing = "nothing" in TacticRefused, NothingFound,
///     }
/// ([`crate::elab::error::ElabError::with_sides`]), a field called `expected` or `actual` is held to the side of that name in audited builds.
/// ([`crate::message::Parts::strip_prefix`]).
/// ([`crate::tactic::At::told_anew`]), with words around it; or a refusal that another refusal quotes ([`crate::elab::error::ElabError::held`]). It has its words as they stood, with
/// ([`NamedItem::as_code_spells_it`]).
/// (NOT SETTLED: it is an expression, and this flattens it; and its maker takes any string, where it should take the kernel's level and the printer.)
/// /// What it finds.
/// [`crate::shaped!`]'s table of a home's variants: code, name, fields with their types as written.
/// [`crate::tactic`]'s head). `of a tactic` is written as it stands. After the code come a variant of [`KindOfATactics`] and one of [`Class`], both bare, with no `use`: a name that is
/// [`LARGEST_FINDING`] bytes, held as it is compiled: what is large goes into a `Box`. A plug-in's codes need be unique only among themselves. In the report the fields stand under a key of
/// [`Worded`] alone. antt's own tactics declare theirs so too, as each is converted.
/// [`Worded`] only if a sentence says them by [`Wording::clause`]. One type to each call of the macro.
/// `#[non_exhaustive]`, and writes [`Shaped`], [`Found`], [`OfATactic`] and the table `VARIANTS`; the author writes [`Worded`]. The enum may have any name. It is at most
/// ```
/// ```
/// ```compile_fail,E0277
/// ```compile_fail,E0603
/// `Elab`'s makers, the scope checker's and the session's, of the item or of the place where the author wrote it; but for a name that Rust code spells out
/// `matter/<home>.rs`, and adds the `pub mod` line above: the public path stays.
/// `pub enum Finding in KernelRejected { /// doc  Variant = "its-code" of KernelsKind { … }, … }`: the findings of the kind that holds one of the kernel's own kinds, `antt_terms::ErrorKind`: each
/// `pub enum Finding in Kind { /// doc  Variant = "its-code" { field: Type, … }, … }`: a kind's findings. The code is a string of its own, so that renaming a variant leaves
/// `pub enum Name of a tactic { /// doc  Variant = "its-code" in Kind, Class { field: Type, … }, … }`: what a tactic's code finds ([`OfATactic`]; how it is used:
/// `pub enum Name { /// doc  Variant { … }, … }`: the forms of a clause. `pub struct Name { pub field: Type, … }`: a clause that has one form.
/// `pub struct Name(pub Type);`: another name for a datum. These three derive the same four traits and are `#[non_exhaustive]` too; a variant with no field has no braces; they want a
/// `tests::matches_words_of_texts::a_mismatch_in_a_case_whose_goal_names_what_is_matched_on_says_so`.)
/// `◌+◌` with `a` and `b` gives `a + b`. None unless `operator` is an operator's name with exactly so many holes.
/// A clause of a sentence that is made by code not yet converted: its parts as they are. A sentence is a tree of clauses, made over several functions, and is converted from
/// A datum as a tactic hands it over.
/// A field, for code that walks any variant: the report's JSON, the audit of an error, a count.
/// A file's path, as a sentence displays it ([`std::path::Path::display`]). It is as THE RUN saw it, relative or absolute as it was given: it says nothing on another machine, or to a run that
/// A kind's enum of findings.
/// A metavariable's name as the message's terms show it: `?3` or `?ℓ0`. One unit. It means something within one message.
/// A module, which is named as an item is. `whole()` is its whole name, as the session names it, from its library on; `None` of a module that antt has only read the name of and
/// A name, which is one unit, with how it is written where the message stands. The spelling is taken where the message is made: it hangs on what is in scope there. Made only by
/// A part of an operator's name: the `+` of `◌+◌`, the `then` of `if◌then◌else◌`. A part is no name: it names nothing by itself, and it is stated as the operator's name holds it.
/// A piece of syntax as a declaration IN RUST spells it. So far a tactic's: what follows its name in one way of calling it, with the places named ([`crate::tactic::Shape::shown`]: `L at h`), or
/// A place whose parts are being written.
/// A sentence that a tactic gave in words alone (`No::in_words`). antt does not know what it says. (It is no [`NotYet`]: nothing of antt's is left to convert here.)
/// A syntax that a file's header imports ([`crate::token::SyntaxImport`]), as a datum of a message: its two delimiters, its word if it has one, the export's own name, and the module that it
/// A term as a refusal's matter holds it, and as it reads computed ([`Added::LongTermsAreShownComputed`], [`Added::WhatShortTermsComputeTo`]).
/// A term or a type that a message shows. A face or a dimension too: it is a term, and needs no type of its own.
/// A type that [`crate::shaped!`] declares with fields.
/// A universe level as it is written where the message stands, with the level metavariables that are solved by then put in.
/// an option's word ([`crate::tactic::Opt::word`]: `depth`). It is no text of the author's, and it names no item. Made of the thing itself (the shape, the option), and of no string.
/// Another message, whole, which a finding holds: a refusal that is told anew, as antt's own fault ([`crate::elab::error::ElabError::told_anew`]) or as a tactic's failure
/// antt's own homes.
/// antt_elab::shaped! {
/// before there were classes, and no error's kind is to move.
/// can be made again ([`Added::WhereTheValuesDiffer`]). (`ElabError::with_sides` says the same of a mismatch's two TYPES, the expected one first.)
/// day that this TYPE is deleted, which the compiler proves.
/// Declares a type of data from ONE list. Six forms. The third is for the author of a tactic, in whatever crate, with the three after it for what its fields hold; the first two are for
/// Declares, from ONE list of the kinds and their homes: [`Matter`], the table of all homes, and the way from a matter to its finding. (The `mod` lines of the homes that have a file
/// field it is free. No field of any form may be called `code`, `form`, `since`, `added` or `cut`: the report's JSON has those keys for itself (`report::matter_json`) ([`may_name_a_field`], asked as the type is compiled).
/// has not found. `spelled()` is what the sentence writes where it stands: the whole name, a path as a line of the file writes it, or the last name alone. `module()` is `None`.
/// How much of the two computed sides is told.
/// impl antt_elab::matter::Worded for Failure {
/// in its diff. (One helper that many call counts as one: the bytes in the audit's log, TO COME, are the other measure.) And the work is done on the
/// is taken from, each as the import has it. None of them is the author's text at the error's place, and none is the name of an item of the language. Which of
/// IT HAS A BOTTOM. Each is tagged with WHICH clause it is ([`Outstanding`], a closed list, each with the work that will convert it), so a catch-all shows as a row of that
/// its advice and all else that a message holds, and its own matter, entries and marks, where it had any ([`crate::message::Message::matter`]).
/// kind is no variant here, so a finding that names one does not compile. A new tactic wants the first two alone: the others are the kinds under which antt's own tactics have refused since
/// let _ = antt_elab::elab::error::ElabError::of(antt_elab::span::Span::default(), Failure::Nothing);
/// let _ = antt_elab::matter::HeldMessage(Box::new((kind, antt_elab::message::Message::default())));
/// let kind = antt_elab::elab::error::ElabErrorKind::Internal;
/// list. A caller can read its parts. A test pins the number of places that make one, file by file (`tests::the_clauses_not_yet_converted_are_counted`), so that a change which adds one says so
/// Makes data of parts, where the call stands. What it makes goes by the part alone.
/// neither does not compile. A variant with no field has no braces. The macro derives `Clone`, `PartialEq`, `Eq` and `Debug`, which each field's type must have, marks the type
/// No home's enum of findings is larger, in bytes: what is large goes into a `Box`. (The largest today is `NestedRecursion`'s, 120 bytes.)
/// ONE ROAD LEADS HERE FROM ANOTHER CRATE, [`crate::tactic::At::found`], with its second form [`crate::tactic::At::told_anew`]: this type has no public maker, and a tactic's enum does not turn into a [`Matter`]:
/// One side of a refusal, as the clause on what the two compute to tells it.
/// One side of a refusal, as the refusal quotes it.
/// or a piece of one (`names.rs`). Such a string is quoted as it came, and may hold anything, a line's end too.
/// pub enum Failure of a tactic {
/// public trait, so the compiler does not hold that: a test over the files under `matter/` does (`tests::only_matter_rs_says_what_a_datum_is`), which a determined hand can get
/// Puts [`crate::report::where_they_differ`]'s clause on two values, what was found first and then what is required, before what `message` found, if it has any. It is made of the two alone, so it
/// round, and which does not look outside that folder.
/// stand written out below it: the gate's look for orphan modules goes by the text.)
/// strengthens a hint; one takes hints back, which the matter still holds: whoever reads a matter reads these with it. A change that has no
/// such a line.
/// text nor a piece of an import.
/// That rests on the field's being private, so that the one maker fills it (`tools/recursion-audit/allowed.txt` leans on it):
/// The aside of [`Added::AMotiveBindsTheIndicesFirst`].
/// The aside of [`Added::InOneOfTheCasesCovered`].
/// The aside of [`Added::TheGoalNamesWhatIsMatchedOn`]; `x`: the variable as it is written. (Both remedies are followed, and the text then admitted, in
/// The author's own text, quoted on one line. Made of a place in the source, by `Elab::quoted`, of a piece of the text that was kept earlier, by `Elab::quoted_as_kept`, or of a
/// The clause of [`Added::WhatALongSideComputesTo`].
/// The finding of this code, if `variants` have it.
/// The homes in which nothing is converted yet, each an empty enum `Finding` in a module of its own here. Whoever converts a kind's first place takes its line out, writes
/// The kinds of error that a tactic's finding may be of. What says that a limit was met, that the kernel refused or that another declaration failed is the elaborator's alone to say: such a
/// the pin behind; lower case, with hyphens; unique over all homes; never renamed. A DOC COMMENT IS REQUIRED on the type and on each variant, in every form (the pattern takes `#[doc = …]` and no other attribute); on a
/// the root down.
/// The token at which a stretch of antt text inside a plug-in's syntax is to end. The plug-in's own code names it (`until` of `crate::plugin::LexScope::antt`): so it is neither the author's
/// their own, `"found"`; the five names above are refused all the same, so that there is one rule. Where the tactic gives its error sides
/// them a sentence is about is for the finding to say.
/// token's text, a name's or a character's, by the reader: the lexer, the layout pass and the parser (`parse/found.rs`). By that last maker too: a string that a front end handed over as a name,
/// TWO LEVELS AND NO MORE: a message whose own matter holds a message in its turn is held with its words alone ([`HeldMessage::of`]). So a matter's depth is bounded, however often a refusal is told anew.
/// variant here marks the message instead ([`crate::message::Message::since`]).
/// variant names which.
/// was started in another folder, so nobody is to compare it across those. What of it is no UTF-8 is shown as U+FFFD, so the text need not open the file. Made of the path itself, and of no string.
/// What a field of a variant may be: none holds a handle into a session, and none is a plain string. This file and [`crate::shaped!`] alone are to say what is one. It is an ordinary
/// What a sentence is written into. English goes in as `&'static str` alone, so a sentence that was computed elsewhere cannot be passed.
/// What a tactic's code finds: a value of an enum that the tactic's crate declares by [`crate::shaped!`]'s form `pub enum Name of a tactic { … }`, which writes all of this; its author writes
/// What a tactic's own code found, with whose call it was ([`Matter::ByATactic`]).
/// What antt's own tactics find is read back. A plug-in's enum is not known here.
/// What can be said in words: an enum of findings, or a clause of one.
/// What has been written of a place: its text, and what form that has, by which whoever holds it brackets it.
/// What sort of failure a tactic's is, whichever tactic's: what a caller can act on without knowing the tactic. It promises nothing of the finding's fields.
/// What stands for a term over variables that are not at hand any more ([`NotWritten::ItsVariablesAreGone`]).
/// What the two sides are that a refusal holds against each other.
/// What was done to a message after it was made of its matter, as data: each is done again by [`Added::apply`], so that the audit can hold the message to it. Most add a clause; one
/// Whether a field of a type that [`crate::shaped!`] declares may have this name. (Public for the macro's sake, which another crate expands.)
/// Which clauses are outstanding. Each line says what the clause is, which code makes it, and after "converted with" the work together with which it will be converted. A new one wants
/// Which of a refusal's two sides one is.
/// Why a term is not written out. Each has its own words in the term's place.
/// Why hints on what does not unfold are taken out of a message.
/// Words, names, quoted text, declared syntax and numbers that follow one another make ONE part, as a `format!` string does today: some readers go by a message's first string
/// }
/// }
/// }
const _: () = {
const SHOWN_WHERE_THE_VARIABLES_ARE_GONE: &str = "(not shown: its variables are not at hand here)";
crate::wire!(
crate::wire!(
crate::wire!(
crate::wire!(never DeclaredSyntax);
crate::wire!(struct EndingToken(text));
crate::wire!(struct FilePath(text));
crate::wire!(struct HeldMessage(held));
crate::wire!(struct ImportedSyntax { word, open, close, export, module });
crate::wire!(struct MetaName(text));
crate::wire!(struct NamedItem { whole, spelled, spelled_from, module, out_of_reach, instance });
crate::wire!(struct NamePart(text));
crate::wire!(struct NotYet { what, parts });
crate::wire!(struct Quoted(text));
crate::wire!(struct ShownLevel(text));
crate::wire!(struct WordsOfATactic(text));
enum Shape {
fn in_operator_form(operator: &str, holes: &[String]) -> Option<String> {
fn show_computed(message: &mut crate::message::Message, terms: &[ShownComputed]) {
homes! {
impl Added {
impl ByATactic {
impl Class {
impl Clone for ByATactic {
impl Compared {
impl Computed {
impl crate::message::Message {
impl crate::wire::Wire for ByATactic {
impl Datum for antt_terms::ErrorKind {
impl Datum for bool {
impl Datum for crate::elab::error::Limit {
impl Datum for crate::elab::error::LimitMet {
impl Datum for crate::message::Import {
impl Datum for crate::message::ImportRefused {
impl Datum for crate::message::NotHad {
impl Datum for crate::message::Place {
impl Datum for crate::span::Span {
impl Datum for crate::token::Rw {
impl Datum for DeclaredSyntax {
impl Datum for EndingToken {
impl Datum for FilePath {
impl Datum for HeldMessage {
impl Datum for i128 {
impl Datum for ImportedSyntax {
impl Datum for MetaName {
impl Datum for NamedItem {
impl Datum for NamePart {
impl Datum for NotYet {
impl Datum for Quoted {
impl Datum for ShownLevel {
impl Datum for ShownTerm {
impl Datum for u32 {
impl Datum for u64 {
impl Datum for usize {
impl Datum for WordsOfATactic {
impl DeclaredSyntax {
impl dyn Makes + '_ {
impl EndingToken {
impl Eq for ByATactic {}
impl FilePath {
impl HeldMessage {
impl ImportedSyntax {
impl KindOfATactics {
impl matches::Skeleton {
impl Matter {
impl MetaName {
impl NamedItem {
impl NamePart {
impl NotWritten {
impl NotYet {
impl PartialEq for ByATactic {
impl Quoted {
impl ShownLevel {
impl ShownTerm {
impl SideIs {
impl Worded for Matter {
impl Wording {
impl WordsOfATactic {
impl<'s> Open<'s> {
impl<T: Datum> Datum for Box<T> {
impl<T: Datum> Datum for Option<T> {
impl<T: Datum> Datum for Vec<T> {
macro_rules! homes {
macro_rules! shaped {
macro_rules! stubs {
mod matches_words;
mod tests;
pub const fn may_name_a_field(name: &str) -> bool {
pub const LARGEST_FINDING: usize = 128;
pub enum Added {
pub enum Class {
pub enum Compared {
pub enum Data<'a> {
pub enum KindOfATactics {
pub enum NotWritten {
pub enum Outstanding {
pub enum ShownTerm {
pub enum SideIs {
pub enum Told {
pub enum WhyDropped {
pub fn field<T: Datum>(
pub fn form_of(part: &Part) -> Option<(&str, &[(String, Part)])> {
pub fn of_code<T: Datum>(
pub mod any_tactic;
pub mod at_a_limit;
pub mod boundary_mismatch;
pub mod cannot_infer;
pub mod clause_not_confirmed;
pub mod clauses;
pub mod constructor_arity;
pub mod constructor_of_wrong_type;
pub mod depends_on_unadmitted;
pub mod expected_data_type;
pub mod expected_function_type;
pub mod expected_record;
pub mod expected_type;
pub mod implicit_not_determined;
pub mod implicit_required;
pub mod index_equation_not_solved;
pub mod internal;
pub mod kernel_rejected;
pub mod layout;
pub mod level_too_large;
pub mod matches;
pub mod missing_cases;
pub mod names;
pub mod nested_recursion;
pub mod no_module;
pub mod not_a_signature;
pub mod not_exact_split;
pub mod not_strictly_positive;
pub mod not_structural;
pub mod not_yet_supported;
pub mod numeral_too_large;
pub mod overlapping_clauses;
pub mod parse;
pub mod reason;
pub mod resource_limit;
pub mod rewrite_needs_path;
pub mod rewrite_no_occurrence;
pub mod scope;
pub mod scrutinee_in_case;
pub mod type_mismatch;
pub mod unreachable_clause;
pub mod unsupported;
pub struct ByATactic {
pub struct Computed {
pub struct DeclaredSyntax(&'static str);
pub struct EndingToken(Box<str>);
pub struct FilePath(Box<str>);
pub struct HeldMessage(Box<(crate::elab::error::ElabErrorKind, crate::message::Message)>);
pub struct ImportedSyntax {
pub struct MetaName(Box<str>);
pub struct NamedItem {
pub struct NamedModule(pub NamedItem);
pub struct NamePart(Box<str>);
pub struct NotYet {
pub struct Quoted(Option<Box<str>>);
pub struct ShownComputed {
pub struct ShownLevel(Box<str>);
pub struct Side {
pub struct Wording {
pub struct WordsOfATactic(Box<str>);
pub trait Datum {
pub trait Found: Worded + Shaped {
pub trait Makes {
pub trait OfATactic:
pub trait Shaped {
pub trait Worded {
pub type Part = antt_tree::call::Datum;
pub type Variants = &'static [(
pub(crate) fn a_long_side(is: &str, computed: &ShownTerm) -> String {
pub(crate) fn a_motive_binds_the_indices_first(indices: usize) -> String {
pub(crate) fn begin_with_where_the_values_differ(
pub(crate) fn in_the_case(case: &matches::Skeleton, unnamed_parts: bool) -> String {
pub(crate) fn the_goal_names_what_is_matched_on(x: &str) -> String {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
shaped! {
struct Open<'s> {
struct Written<'s> {
stubs! {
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
};
