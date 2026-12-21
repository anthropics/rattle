



















































































































































































































                                    Some(Part::AsPrinted(plain.clone()))
                                (None, _) => Some(part.clone()),
                                (Some((_, plain)), _) => Some(Part::Unsorted(plain.clone())),
                                (Some((_, plain)), _) if plain.is_empty() => None,
                                (Some((_, plain)), Part::AsPrinted(_)) => {
                                }
                            false => written(&whole),
                            match (reading_of(text), part) {
                            None
                            true => crate::names::written_behind_package(&whole),
                            }
                        "`package.` must be followed by a library's name, and `{first}` is neither `{own}` nor a library that `{own}` declares as a dependency. The module `{first}` of `{own}` is written `{}`",
                        "`{first}` is a module at the top of the library `{own}`, and is not in scope here: a path's first name is read among this module's own `mod` children and what its `use` lines bring, and then among the libraries. From here it is `{}`",
                        "a path that is handed over as data begins at the libraries, and `{first}` is none that `{own}` may name: its own name, or a library that it declares as a dependency. The module `{first}` of `{own}` itself is `{}`",
                        "rests on module `{}`, which {stopped}",
                        crate::names::written_behind_package(&whole)
                        format!("could not be checked, because a limit was met ({words})")
                        format!("could not be checked, because of a bug in antt ({words})")
                        match behind_package {
                        named.push(name);
                        part => Some(part.plain()),
                        Part::AsPrinted(text) | Part::Unsorted(text) => {
                        Part::ToDo(text) if reading_of(text).is_some_and(|it| it.1.is_empty()) => {
                        written(&bottom.module)
                        written(&whole)
                        }
                        }
                        }
                    "is private to `{}` and the modules below it",
                    "{no_child}; nor is `{child}` a name of module `{parent}`, which has no text: {of_the_parent}"
                    ),
                    ),
                    ),
                    ),
                    .collect(),
                    .filter_map(|part| match part {
                    added: Vec::new(),
                    false => format!(
                    if !named.contains(&&**name) {
                    matter: Some(matter),
                    None => "elsewhere".to_string(),
                    None => format!("`{parent}` has no such child"),
                    Part::Unsorted(not_had.words())
                    Part::Unsorted(refused.words())
                    PathCame::AsData => format!(
                    PathCame::BehindPackage => format!(
                    PathCame::Plain => format!(
                    Some(from) => format!("`{}`", crate::names::written(from)),
                    Some(why) => why.clone(),
                    StoppedBy::ABug => {
                    StoppedBy::ALimit => {
                    StoppedBy::Errors => format!("has errors ({words})"),
                    super::RunLimit::Memory => antt_terms::store::Resource::StoreBytes,
                    super::RunLimit::Steps => antt_terms::store::Resource::Steps,
                    touched: Vec::new(),
                    true => stopped,
                    written(parent)
                    }
                    }
                    }
                    })
                "check or format this file with the program that embeds antt together with that plug-in (antt's docs/surface-syntax.md, on imported syntax)".to_string(),
                "has no `{}` that can be named from here",
                "is private to `{}` and the modules below it, so `pub use` cannot pass it on",
                "module `{}` has no child `{}`, and only a module has syntax to give",
                "module `{}` has no child `{}`, so it is no module",
                "module `{}`: that library is mounted here, at `{}`, so its name cannot be written",
                "not found: `package.` must be followed by a library's name, and `{}` is neither this library's name nor that of a library that it declares as a dependency. For a child of this module, or a module that a `use` line of it brings, leave `package.` out",
                "not found: `{}` is no child of the module that writes it and no module that a `use` line of it brings, and it is neither this library's name nor that of a library that it declares as a dependency",
                "the module `{}` cannot be had: {}",
                "the path leads back to the module that writes it. If it names a child, add that child's `mod` line to that module's header; the module's own items need no `use` line".to_string(),
                "this import brings syntax, which only a plug-in's module exports, and no plug-in is registered for `{}` here",
                "{} PASSED-OVER {:?}",
                "{}, or `use` here without `pub`",
                && !unfolded.is_empty()
                && (unfolded.iter()).all(|tried| may.unfolds.iter().any(|named| named == tried))
                && before.ends_with("; ")
                && matches!(&part, Part::MayDo(may) if !may.hint.starts_with(" — "))
                (_, Part::Unsorted(more)) if more.is_empty() => {}
                (parts.0.iter())
                (self.found.0).pop_if(|it| matches!(it, Part::Unsorted(it) if it.is_empty()));
                (Some(Part::Unsorted(text)), Part::Unsorted(more)) => text.push_str(more),
                )
                )
                *advice = plain(advice);
                *by == StoppedBy::Errors && *module == bottom.module
                *part = Part::ToDo(std::mem::take(&mut may.hint));
                *words = format!("{}{}", crate::session::A_CYCLE, all.join(" → "));
                ..
                ..
                ..
                ..
                ..More::default()
                .by_the_path_as_written(&format!("({written} {})", crate::names::braces(levels))),
                .collect()
                .map(|p| spelled(p).map_or_else(|| part(p), Into::into))
                // (a hint with no dash of its own was led by a semicolon, which goes with it)
                // (A matter can hold parts, in a clause that is not converted yet, and so a refused import with a [`Bottom`] of its own. The message that is held has NO matter:
                // `None` is honest, and the nesting stays two levels deep whatever a matter holds.)
                [had, shown, plain].into_iter().for_each(followed);
                [None, None]
                [Some(module), Some(below)]
                _ => joined.push(part.clone()),
                _ => {}
                advice,
                advice: advice.as_ref().map(in_words),
                advice: advice.map(Parts),
                all.push(between);
                antt_syntax::part(&self.plain()).into_owned()
                before.truncate(before.len() - "; ".len());
                behind_package,
                behind_package: true,
                bottom,
                by: StoppedBy::ABug,
                by: StoppedBy::ALimit,
                came,
                changed = true;
                child,
                child,
                child,
                child,
                children_given,
                children_given,
                children_given: true,
                clause.push_str("; ");
                clause.truncate(clause.len() - 2);
                crate::names::shown(&self.mounts.written(first))
                crate::names::shown(first),
                crate::names::shown(name)
                crate::names::written(&module),
                first,
                first,
                for name in &may.unfolds {
                format!(
                format!(
                format!("module `{}` {finding}", crate::names::shown(&written))
                format!("module `{}` {finding}", crate::names::shown(module))
                format!("module `{}`: {finding}", crate::names::shown(&self.written))
                format!("module `{}`: {finding}", crate::names::shown(&written))
                format!("{THEN}{flag}")
                had.0.push(then());
                had.push(advice);
                hint: may.hint.strip_prefix(prefix)?.to_string(),
                host,
                host: *host,
                let (first, own) = (written(first), written(own));
                let (parent, child) = (written(parent), written(child));
                let all = Vec::from_iter(on.iter().chain([&*module]).map(written));
                let below = &mut std::sync::Arc::make_mut(bottom).module;
                let flag = antt_text::words::the_commands_flag(resource).expect("each has a flag");
                let from = match named_from {
                let no_child = match of_the_child {
                let resource = match limit {
                let stopped = match by {
                let wants = wants_pub(parent, child, *children_given);
                let whole = format!("{own}.{first}");
                let words = bottom.words();
                let written = self.mounts.written(&self.written);
                let written = self.mounts.written(&self.written);
                let written = |it: &String| crate::names::written(&mounts.written(it)).to_string();
                library: own,
                match *module == bottom.module {
                match came {
                matter.code(),
                may_lack_a_mod_line: true,
                module, words, on, ..
                more.typed.touched
                named_from,
                None
                of_the_child,
                of_the_child.as_deref().is_some_and(begin_with_a_verb)
                of_the_parent,
                on_natives: may.on_natives,
                on_unfolding: may.on_unfolding,
                parent,
                parent,
                parent,
                parent,
                parent, named_from, ..
                part => part.clone(),
                Part::Clipped(t.plain().clone().into(), *most)
                Part::Import(import) => import.spell_the_imports(scope),
                Part::ImportRefused(refused) => refused.spell_the_imports(scope),
                Part::ImportRefused(refused) if matches!(refused.why, WhyNot::Stopped { .. }) => {
                Part::NotHad(not_had) => not_had.why.spell_for(scope),
                Part::NotHad(not_had) if matches!(not_had.why, WhyNot::Stopped { .. }) => {
                Part::Term(term.with_every_implicit_written().with_no_fold().into())
                perhaps,
                perhaps,
                perhaps: *perhaps,
                plainly,
                plainly,
                plainly: plainly.clone(),
                raising,
                raising,
                raising: *raising,
                self.found.0.push(part);
                Some(format!("to be named from {from} {wants}"))
                Some(Part::Term(term.clone()))
                typed: _,
                typed: Typed {
                typed: Typed::default(),
                unfolds: may.unfolds.clone(),
                wants_pub(parent, child, false)
                why.words()
                written(child)
                written(child)
                written(first)
                written(first)
                written(parent)
                written(parent),
                written(parent),
                written(root)
                | Door::DropTheHintsOnUnfolding
                | Door::Plain
                | Door::ShowInstead
                | Door::WithoutTheAdvice
                | WhyNot::AtTheTop { .. }
                | WhyNot::Cycle { .. }
                | WhyNot::InWords { .. }
                | WhyNot::NeitherChildNorName { .. }
                | WhyNot::NoSuchBeginning { .. }
                | WhyNot::NoSuchChild { .. }
                | WhyNot::NotUsable { .. }
                |part: &Part| matches!(part, Part::Unsorted(text) if text.starts_with('\n'));
                }
                }
                }
                }
                }
                },
                };
                };
                };
                };
            "a message says other than its matter, {}",
            "it must be given as a `pub` child of `{parent}`, whose children are not declared by `mod` lines: the program that embeds antt gives them (`Plugin::children`)"
            "it wants `pub mod {}` in `{parent}`",
            "module `{}`{join}{}",
            "{} +{}",
            && *advice == theirs.advice
            && *perhaps == theirs.perhaps
            && *plainly == theirs.plainly
            && *raising == theirs.raising
            && let Some(added) = added()
            && let Some(advice) = &mut more.advice
            && let Some(at) = text.find(mark)
            && let Some(crate::matter::Matter::ByATactic(by)) = &mut more.typed.matter
            && more.typed.matter.is_some()
            && more.typed.touched.len() > before
            (false, false) => Since::SaysOther,
            (false, true) => Since::SaysMore,
            (import.path, import.path_is_text) = (short, true);
            (message.found.0).extend(advice.0.into_iter().filter(is_an_aside));
            (parts.iter())
            (true, _) => Since::Whole,
            )
            )),
            ));
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            *advice = advice.with_strings_joined();
            *behind_package = self.covers(antt_text::show::first_name(&self.placed(library)));
            *module = mounts.written(module).into_owned();
            *self,
            *stands = instead.clone();
            ..
            ..Import::module(module)
            ..Import::module(path)
            ..Message::default()
            .any(|node| matches!(node, antt_text::show::Node::Meta(m) if *m == left_out))
            .append(true)
            .collect()
            .create(true)
            .filter(|more| more.typed.matter.is_some())
            .filter(|more| more.typed.matter.is_some())
            .filter_map(|(limit, spoken_of)| spoken_of.then_some(limit))
            .find(|(shown, _)| shown == had);
            .flat_map(|more| &mut more.plainly)
            .get_or_insert_default()
            .map(|limit| {
            .map(|more| more.typed.touched.len());
            .map_or(&[], |more| &more.typed.touched)
            .open(log)
            .plainly
            .push((shown, plain));
            // (an addition after an unseen change cannot be replayed in its place: the message is marked already, and stays so)
            // (it begins with the resolver's words, where it has them)
            // (passed over, and counted: so that the share of such messages is a figure)
            // (the first is a part of a finding, which states each name with its escape)
            // (these name no module, or name it in a resolver's words)
            // (These two are said of the module that was had, and go on from its name. The first names it as the line does: its own path may be private.)
            // (these two repeat a first name as it was written)
            [*one, *other] = full;
            _ => ": ",
            _ => antt_syntax::part(self).into_owned(),
            _ => lines.line_col(src, at.start),
            _ => None,
            _ => None,
            _ => None,
            _ => None,
            _ => None,
            _ => return 0,
            _ => return None,
            _ => String::new(),
            _ => {
            added.apply(&mut again);
            advice,
            advice,
            advice.spell_the_imports(scope);
            advice: Wire::take(from)?,
            again,
            all.push(item);
            at,
            at: token.span,
            behind_package,
            behind_package,
            behind_package: false,
            behind_package: false,
            behind_package: false,
            bottom,
            by.in_the_call_of(tactic);
            by: StoppedBy::of(bottom.error()),
            by_a_glob: None,
            came,
            came: PathCame::Plain,
            child: child.to_string(),
            child: child.to_string(),
            child: child.to_string(),
            children_given,
            children_given,
            column: column as u32,
            column: token.col + 1,
            crate::names::written(child)
            crate::names::written(module),
            crate::span::Placed::Ticket(_) => (0, 0),
            Door::ATrialBoreTheHintOut
            end -= 1;
            end: at.end,
            error: error.limited_by(stopped.limit),
            false => crate::names::written(path).into_owned(),
            false => crate::names::written(path).into_owned(),
            false => had,
            first: first.to_string(),
            first: first.to_string(),
            found,
            found.split_at(found.iter().position(a_line).unwrap_or(found.len()));
            found: in_words(&self.found),
            found: Parts(found),
            from: from.map(str::to_string),
            goes_on: begin_with_a_verb(&words),
            goes_on: false,
            host: _,
            host: None,
            host: None,
            if !clause.is_empty() {
            if !goes(&part) {
            if k > 0 {
            if let Part::MayDo(may) = part
            if let Part::MayDo(may) = part {
            if let Some(advice) = &mut more.advice {
            import.path = self.placed(&import.path);
            let advice = more.advice.take().unwrap_or_default();
            let is_an_aside =
            let k = (0..plainly.len()).find(|k| !taken[*k] && plainly[*k].0 == *text)?;
            let More {
            let mut taken = taken.borrow_mut();
            let one = |part: &Part| match part {
            library,
            library: library.to_string(),
            library: library.to_string(),
            line: line as u32,
            line: token.line + 1,
            match (joined.last_mut(), part) {
            match part {
            matter.code()
            matter.code(),
            matter.spell_the_imports(scope);
            message.touch(Door::Plain);
            message.touch(Door::WithoutTheAdvice);
            module: module.map(str::to_string),
            module: module.to_string(),
            module: module.to_string(),
            module: module.to_string(),
            module: module.to_string(),
            module: module.to_string(),
            module: None,
            module_as: None,
            More {
            more.perhaps = false;
            more.plainly.clear();
            more.typed = Typed::default();
            more.typed.added.iter_mut().for_each(anew);
            more.typed.added.len()
            more.typed.added.push(added);
            more.typed.touched.push(by);
            more.typed.touched.truncate(before);
            more: self.more.as_deref().map(more).map(Box::new),
            more: Some(Box::new(More {
            mounts: Default::default(),
            name: name.to_string(),
            name_as: None,
            named_from: named_from.map(str::to_string),
            names,
            names: vec![name.to_string()],
            names: Vec::new(),
            Node::Pi(..) | Node::ImplicitPi(..) | Node::Times(_)
            None => &mut self.found,
            none => *none = Some(advice.into()),
            None => finding,
            None => line,
            None => plainly.insert(0, (shown, had)),
            None => StoppedBy::Errors,
            None if had == first => followed(had),
            None if stopped.blames_antt() => StoppedBy::ABug,
            note_an_audit(format_args!(
            Notion::ImportLine { plural: false } => "`use` line",
            Notion::ImportLine { plural: true } => "`use` lines",
            other => other,
            other => other,
            other => other,
            other => other,
            other => other.clone(),
            other => other.clone(),
            parent: parent.to_string(),
            parent: parent.to_string(),
            parent: parent.to_string(),
            Part::AsPrinted(text) | Part::Unsorted(text) | Part::ToDo(text) => text.into(),
            Part::AsPrinted(text) | Part::Unsorted(text) | Part::ToDo(text) => text.is_empty(),
            Part::Clipped(t, most) => clipped(&as_far_as_it_was_reached(t), *most as usize).into(),
            Part::Clipped(t, most) if t.reads_otherwise_plainly() => {
            Part::Clipped(term, most) if *most as usize > crate::report::BY_SHAPE.width => {
            Part::Import(import) => crate::names::use_line(import).into(),
            Part::ImportRefused(refused) => refused.words().into(),
            Part::MayDo(may) => (&may.hint).into(),
            Part::MayDo(may) => may.hint.is_empty(),
            Part::MayDo(may) => Part::MayDo(Box::new(MayDo {
            Part::NotHad(not_had) => not_had.words().into(),
            Part::NotHad(not_had) => Some(&not_had.why),
            Part::Notion(notion) => notion.words().into(),
            Part::Place(p) => format!("{}:{}", p.line, p.column).into(),
            Part::Place(p) if p.line == 0 => A_HOSTS_PLACE.into(),
            Part::Place(place) => Some(written(place)),
            Part::Term(_)
            Part::Term(_) => Some(self.clone()),
            Part::Term(t) => as_far_as_it_was_reached(t).into(),
            Part::Term(t) if t.reads_otherwise_plainly() => Part::Term(t.plain().clone().into()),
            Part::Term(t) | Part::Clipped(t, _) if t.reads_otherwise_plainly() => {
            Part::Term(t) | Part::Clipped(t, _) if t.supposes_a_line() => self.plain(),
            Part::Term(term) => Part::Clipped(term, most),
            Part::Term(term) => Part::Term(term.in_full_with_whole_operators_kept().into()),
            Part::Term(term) => Part::Term(term.with_every_implicit_written().into()),
            Part::Term(term) => {
            Part::ToDo(first) => Part::ToDo(first.strip_prefix(prefix)?.to_string()),
            Part::Unsorted(first) => Part::Unsorted(first.strip_prefix(prefix)?.to_string()),
            Part::Unsorted(text) => Part::Unsorted(cut(&text)),
            Part::Words(text) => (&**text).into(),
            Part::Words(text) => Part::Words(cut(&text).into()),
            Part::Words(text) => text.is_empty(),
            Parts(
            Parts(parts.0.iter().map(one).collect())
            path: module.to_string(),
            path_is_text: false,
            perhaps,
            perhaps,
            perhaps: Wire::take(from)?,
            plainly,
            plainly,
            plainly: Wire::take(from)?,
            public: false,
            raising,
            raising,
            raising: Wire::take(from)?,
            refused: Box::new(refused),
            renamed: None,
            return 0;
            return crate::m![Place::new(src, lines, at)];
            return false;
            return message;
            return None;
            return None;
            return self.begin_as_printed(shown, String::new());
            return short;
            return text.to_string();
            return why;
            return;
            return;
            return;
            return;
            return;
            return;
            return;
            root: root.to_string(),
            SaidOfAModule::ByItsName => why.said_of(&module),
            SaidOfAModule::CannotBeHad => format!(
            scope().spell_refusal(self);
            self,
            self,
            self,
            self.begin_otherwise_as_printed(shown);
            self.prepend(Part::AsPrinted(shown));
            self.prepend(Part::AsPrinted(shown));
            self.reads_plainly(shown.clone(), plain);
            self.touch(Door::Append);
            self.touch(Door::ATrialBoreTheHintOut);
            self.touch(Door::HintBeforeTheOthers);
            self.touch(Door::Prepend);
            self.touch(Door::SpeaksOfRaising);
            self.words()
            Some(&plainly[k])
            Some((shown, plain)) if had == first || (had.is_empty() && plain == first) => {
            Some(_) => StoppedBy::ALimit,
            Some(advice) => advice,
            Some(had) => {
            Some(its_own) => its_own.0 = shown,
            Some(levels) => line
            Some(Part::AsPrinted(shown)) => shown.clone(),
            Some(remedy) => format!("{finding}{joint}{remedy}"),
            start: at.end,
            std::sync::atomic::Ordering::Relaxed,
            taken[k] = true;
            term.node(term.root()),
            text.push_str(&parts(advice));
            text.push_str(THEN);
            text.truncate(at + mark.len());
            true => &{ plainly }.find(|(shown, _)| shown.is_empty())?.1,
            true => crate::names::written_behind_package(path),
            true => crate::names::written_behind_package(path),
            typed,
            typed: _,
            typed: Wire::take(from)?,
            unfoldable: false,
            usize::from(!more.typed.added.is_empty()),
            why => why.by(&self.mounts).with_the_remedy(self.finding()),
            why,
            why: why.to_string(),
            WhyNot::AtALimit { .. } => "limit",
            WhyNot::AtALimit { limit, .. } => Some(*limit),
            WhyNot::AtTheTop {
            WhyNot::AtTheTop { .. } => "at-the-top",
            WhyNot::AtTheTop { first, library, .. } => Some(format!("{library}.{first}")),
            WhyNot::AtTheTop { library, .. } => [Some(library), None],
            WhyNot::Cycle {
            WhyNot::Cycle {
            WhyNot::Cycle { .. } => "cycle",
            WhyNot::Cycle { module, .. }
            WhyNot::Cycle { words, .. }
            WhyNot::InWords { .. } => "in-words",
            WhyNot::InWords { goes_on, .. } => *goes_on,
            WhyNot::InWords { module, .. } => module.clone(),
            WhyNot::NeitherChildNorName {
            WhyNot::NeitherChildNorName { .. } => "neither-child-nor-name",
            WhyNot::NeitherChildNorName { of_the_child, .. } => {
            WhyNot::NoChildToGiveSyntax { .. } => "no-child-to-give-syntax",
            WhyNot::NoChildToGiveSyntax { parent, child } => format!(
            WhyNot::NoPlugin { .. } => "; ",
            WhyNot::NoPlugin { .. } => "no-plugin",
            WhyNot::NoPlugin { .. } => Some(
            WhyNot::NoPlugin { root } => format!(
            WhyNot::NoSuchBeginning {
            WhyNot::NoSuchBeginning { .. }
            WhyNot::NoSuchBeginning { .. } => "no-such-beginning",
            WhyNot::NoSuchBeginning { .. } | WhyNot::AtTheTop { .. } => {
            WhyNot::NoSuchBeginning { .. } | WhyNot::NotUsable { .. } | WhyNot::NoPlugin { .. } => {
            WhyNot::NoSuchBeginning { first, .. } => format!(
            WhyNot::NoSuchBeginning { first, .. } if self.mounts.hide(first) => format!(
            WhyNot::NoSuchChild {
            WhyNot::NoSuchChild {
            WhyNot::NoSuchChild { .. }
            WhyNot::NoSuchChild { .. } => "no `mod` line names it, so it is no module".to_string(),
            WhyNot::NoSuchChild { .. } => "no-such-child",
            WhyNot::NoSuchChild { parent, .. }
            WhyNot::NoSuchName { .. } => "no-such-name",
            WhyNot::NoSuchName { .. } => {
            WhyNot::NoSuchName { module, .. } => [Some(module), None],
            WhyNot::NoSuchName { name, .. } => format!(
            WhyNot::NotPassedOn { .. } => "not-passed-on",
            WhyNot::NotPassedOn { module, .. } => {
            WhyNot::NotPassedOn { module, parent, .. } => [Some(module), Some(parent)],
            WhyNot::NotPassedOn { parent, .. } => format!(
            WhyNot::NotPassedOn { parent, child, .. } => Some(format!(
            WhyNot::NotUsable { .. } => "not-usable",
            WhyNot::NotUsable { why } => format!("is not a usable module — {why}"),
            WhyNot::Private {
            WhyNot::Private {
            WhyNot::Private { .. }
            WhyNot::Private { .. }
            WhyNot::Private { .. } => "private",
            WhyNot::Private { parent, .. } => {
            WhyNot::Private { parent, child, .. }
            WhyNot::Stopped {
            WhyNot::Stopped {
            WhyNot::Stopped { .. } => "stopped",
            WhyNot::Stopped { module, bottom, .. } => {
            WhyNot::Stopped { module, by, bottom } => {
            WhyNot::Stopped { module, by, bottom } => {
            words,
            words: words.into(),
            written: written.to_string(),
            {
            {
            | Part::Clipped(..)
            | Part::Import(_)
            | Part::ImportRefused(_)
            | Part::NotHad(_)
            | Part::Notion(_) => false,
            | Part::Place(_)
            | WhyNot::AtALimit { .. }
            | WhyNot::AtALimit { .. } => false,
            | WhyNot::AtALimit { module, .. }
            | WhyNot::AtALimit { words, .. }
            | WhyNot::AtTheTop { .. }
            | WhyNot::Cycle { .. }
            | WhyNot::InWords { .. } => [None, None],
            | WhyNot::InWords { words, .. } => words.clone(),
            | WhyNot::NeitherChildNorName { parent, .. }
            | WhyNot::NeitherChildNorName { parent, child, .. }
            | WhyNot::NoChildToGiveSyntax { .. }
            | WhyNot::NoChildToGiveSyntax { parent, .. } => [Some(parent), None],
            | WhyNot::NoChildToGiveSyntax { parent, child } => Some(format!("{parent}.{child}")),
            | WhyNot::NoPlugin { .. }
            | WhyNot::NoPlugin { .. }
            | WhyNot::NoSuchBeginning { .. }
            | WhyNot::NoSuchChild { parent, child, .. }
            | WhyNot::NoSuchName { .. }
            | WhyNot::NoSuchName { module, .. }
            | WhyNot::NotPassedOn { .. } => true,
            | WhyNot::NotPassedOn { module, .. } => Some(module.clone()),
            | WhyNot::NotUsable { .. }
            | WhyNot::NotUsable { .. }
            | WhyNot::Stopped { module, .. }
            |end: &usize| (self.0.binary_search_by(|it| it.as_str().cmp(&path[..*end]))).is_ok();
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } = more;
            } => [Some(parent), named_from.as_mut()],
            } => bottom.error().limit,
            } => format!(
            } => format!(
            } => Some(
            } => Some(wants_pub(parent, child, *children_given)),
            } => {
            } => {
            } => {
            } => {
            } else if let Some(Part::Unsorted(before)) = self.found.0.last_mut()
            })
            })),
            })),
            };
        !matches!(
        $(parts.push($piece);)+
        && let Ok(mut log) = std::fs::OpenOptions::new()
        &mut self,
        &self.0
        &self.0
        &self.error
        &self.module
        (advice.into_iter().flatten()).any(|part| antt_syntax::part(part).contains("`unfolding"))
        (clause.starts_with(crate::report::AS_PRINTED)).then(|| clause.clone())
        (found, advice, perhaps): (Vec<Part>, Option<Vec<Part>>, bool),
        (message.raising())
        (more.typed.added.iter_mut().filter(advised)).for_each(|it| it.spell_the_imports(scope));
        (plainly, raising): (Vec<(String, String)>, [bool; 2]),
        (RunLimit::ALL.into_iter().zip(raising))
        (self.0.binary_search_by(|name| name.as_str().cmp(&first))).is_ok()
        (self.more.as_ref())
        (self.more.as_ref()).map_or(&[], |more| &more.typed.added)
        (self.public, self.unfoldable) = (public, unfoldable);
        )
        )
        )
        )
        )
        ));
        ),
        ),
        );
        );
        .any(|verb| words.starts_with(verb))
        .iter()
        // (`first` is the clause as it is shown; or as it reads plainly, where nothing is shown of it)
        // (`pad`, as for a `str`: a width or a precision in the format string counts)
        // (a call that changes nothing marks nothing: else every message that passes here would say that it holds more than its matter)
        // (a message that shows no call reads plainly as it reads: nothing has changed, and nothing is marked)
        // (A module's name is stated as a text must write it: one spelled like a keyword has its marks, `«package»`.)
        // (a part of its own, which begins with the newline: [`Message::without_the_advice`] knows an aside by that)
        // (by the term and not by its text alone: a string can hold the mark's words)
        // (each field by name: one that is added later, and may hold a part, does not pass through unseen)
        // (each field is named, so that one which is added later has to be looked at here)
        // (not the lines that prints suppose: their words are fixed text already)
        // (the advice goes on the sentence, before the lines that were added under it)
        // (there is no header to mend)
        // (Two strings of one message may read alike as shown, two empty ones above all: their plain readings are taken in the order in which they were given, which is
        // (where nothing is shown of it, the clause as it reads plainly: [`Self::another_clause_follows`] knows it by that)
        // (which variants were looked at, and with how much added: one line for each look, for whoever measures how far a set of texts reaches)
        // the order in which the strings stand.)
        /// [`WhyNot::goes_on`]
        /// `module` alone is on the cycle, and its header declares its children: a path to a child that has no `mod` line ends in such a cycle
        /// as [`WhyNot::Private`]'s
        /// how the path came to antt, by which antt's words go
        /// In the importer's text something nearer than the libraries is spelled like `library`, so that from there the module is written `package.library.first`. It is settled
        /// the host gives the children of `parent` ([`crate::session::Modules::children_given`]), so there is no `mod` line to mark `pub`
        /// the host gives the children of the library's root
        /// the module from which the words say that it is to be named. `None`: they say "from elsewhere", as of an import that a host states
        /// the module's whole name, where the resolver gave the path one
        /// the text writes `package.` before the path, so that the importer's own scope was not asked
        /// where an advised line's is ([`Import::behind_package`]): when the text has been read. Until then, and of a path that came as data, which meets no scope: false
        /// why `parent.child` cannot be read, in the resolver's or the plug-in's own words. `None`: `parent` has no such child
        /// why `parent` has no text, in the resolver's or the plug-in's own words
        1
        ABug,
        AddAside,
        AddAsPrinted,
        AddComputed,
        added: impl FnOnce() -> Option<crate::matter::Added>,
        advice.put(to)?;
        Advise,
        ALimit,
        all
        antt_syntax::message(&message)
        antt_syntax::part(&self.with_whole_paths()).into_owned()
        antt_syntax::parts(self.found())
        antt_text::show::layout_as(Surface, term, NAMES, LABELS)
        antt_text::show::lines_by_shape(Surface, term, NAMES, LABELS, room)
        antt_text::show::lines_filled(Surface, term, NAMES, LABELS, room, around)
        Append,
        around: (usize, usize),
        AsData,
        AsPrinted(a),
        assert_eq!(
        ATrialBoreTheHintOut,
        behind_package: bool,
        behind_package: bool,
        behind_package: bool,
        BehindPackage,
        Bottom {
        bottom: std::sync::Arc<Bottom>,
        by: StoppedBy,
        ByItsName,
        came: PathCame,
        CannotBeHad,
        change: impl FnOnce(&mut Message) -> T,
        child: &str,
        child: String,
        child: String,
        child: String,
        child: String,
        children_given: bool,
        children_given: bool,
        children_given: bool,
        children_given: bool,
        Clipped(a, b),
        crate::m![Place::new(src, lines, at), "–", Place::new(src, lines, end)]
        done
        DropTheHintsOnUnfolding,
        else {
        Errors,
        f.pad(&antt_syntax::message(self))
        f.write_str("_")
        false => format!(
        first: String,
        first: String,
        for (k, item) in items.into_iter().enumerate() {
        for added in &more.typed.added {
        for module in modules.into_iter().flatten() {
        for part in &mut self.0 {
        for part in &mut self.found.0 {
        for part in &self.0 {
        for part in &self.found.0 {
        for part in std::mem::take(&mut self.found.0) {
        for stands in self.found.0.iter_mut().filter(|stands| *stands == part) {
        format!(
        format!("{}…", &text[..end])
        goes_on: bool,
        had.into_iter().for_each(|had| self.advise(had));
        HintBeforeTheOthers,
        if !alike(&full[0], &full[1]) {
        if !alike(one, other) {
        if !AUDITED {
        if !hint.0.is_empty() {
        if !import.path_is_text {
        if !more.typed.touched.is_empty() {
        if !parts.0.is_empty() {
        if !parts.0.is_empty() {
        if !self.found.0.iter().any(goes) {
        if !self.raising().any(|spoken_of| spoken_of == limit) {
        if (message.more.as_ref()).is_some_and(|more| !more.plainly.is_empty()) {
        if at == 1 {
        if changed {
        if ends_so(&self.found) || advised.is_some_and(ends_so) {
        if holds_what_was_not_reached(t)
        if let (Some(more), Some(before)) = (&mut self.more, before)
        if let crate::span::Placed::Ticket(_) = at.placed() {
        if let Some(advice) = &mut more.advice {
        if let Some(advice) = message.advice() {
        if let Some(matter) = &mut more.typed.matter {
        if let Some(more) = &mut message.more
        if let Some(more) = &mut message.more {
        if let Some(more) = &mut message.more {
        if let Some(more) = &mut self.more
        if let Some(more) = &mut self.more
        if let Some(more) = &mut self.more {
        if let Some(more) = &mut self.more {
        if let Some(short) = (self.begun_at_a_block(&import.path)).filter(|_| !import.path_is_text)
        if let Some(short) = self.begun_at_a_block(path) {
        if let WhyNot::AtTheTop {
        if matches!(self, WhyNot::AtTheTop { .. }) {
        if message != *self {
        if message != *self {
        if mounts.is_empty() {
        if self.begins_as_printed().is_none() {
        if shown != plain {
        if text.len() <= most {
        Import {
        Import {
        Import(a),
        import.behind_package = !import.path_is_text && self.covers(first);
        ImportRefused {
        ImportRefused(a),
        last.push(format!("\n{aside}"));
        left.0.extend_from_slice(rest);
        let (first, rest) = self.0.split_first()?;
        let (line, column) = match at.placed() {
        let (module, why) = (self.mounts.written(&self.module), self.why.by(&self.mounts));
        let (mut text, mark) = (term(t), antt_text::show::NOT_REACHED);
        let (Part::Term(whole), Part::Term(part)) = (whole, part) else {
        let (sentence, lines) =
        let (text, parts) = antt_text::show::layout_noting_parts(Surface, whole, NAMES, LABELS);
        let [mine, theirs] = [self, other].map(|m| m.more.as_deref().unwrap_or(&nothing));
        let _ = log.write_all(format!("{line}\n").as_bytes());
        let a_line = |part: &Part| matches!(part, Part::AsPrinted(text) if text.starts_with('\n'));
        let advice = self.advice().filter(|_| !self.advice_may_not_bear());
        let advice = self.more.as_ref()?.advice.as_ref()?;
        let advised = self.more.as_ref().and_then(|more| more.advice.as_ref());
        let advised = |added: &&mut Added| !matches!(added, Added::NamesAsWithTheseLines { .. });
        let at = (self.found.0.iter().position(begins_a_line)).unwrap_or(self.found.0.len());
        let at = (self.found.0.iter().position(is_a_hint)).unwrap_or(self.found.0.len());
        let at = self.another_clause_follows(first);
        let at = self.another_clause_follows(first);
        let at = self.another_clause_follows(first);
        let before = (self.more.as_ref())
        let begins_a_line = |part: &Part| matches!(part, Part::AsPrinted(text) | Part::Unsorted(text) if text.starts_with('\n'));
        let clause = format!("{clause}{} ", if follows { ';' } else { ':' });
        let clause = match had.is_empty() {
        let cut = |text: &str| antt_syntax::clipped(text, most as usize);
        let done = change(self);
        let doors = self.changed_by();
        let end = Span {
        let ends = path.match_indices('.').map(|it| it.0).chain([path.len()]);
        let ends_so = |parts: &Parts| antt_syntax::parts(parts.as_slice()).ends_with(aside);
        let error = crate::elab::error::ElabError::new(stopped.kind.clone(), stopped.span, message);
        let finding = why.finding();
        let first = antt_text::atoms::canonical(first);
        let first = import.path.split('.').next().unwrap_or(&import.path);
        let first = match first {
        let first = self.advice().is_none();
        let followed = |clause: &mut String| {
        let follows = crate::report::begins_with_a_clause(&self.finding());
        let found = message.found();
        let full = [&*one, &*other].map(|part| part.clone().in_full());
        let goes = |part: &Part| matches!(part, Part::MayDo(may) if which(may));
        let had = self.more.get_or_insert_default().advice.take();
        let had = std::mem::replace(had, shown.clone());
        let in_words = |parts: &Parts| {
        let is_a_hint = |part: &Part| matches!(part, Part::ToDo(_) | Part::MayDo(_));
        let is_one =
        let its_own = (self.more.iter_mut())
        let join = if self.goes_on() { " " } else { ": " };
        let joint = match self {
        let last = match self.more.as_mut().and_then(|more| more.advice.as_mut()) {
        let left_out = antt_terms::quote::LEFT_OUT.0;
        let line = Import {
        let message = stopped.message.with_stopped_imports_in_words();
        let modules = match &mut why {
        let more = |more: &More| {
        let More {
        let More {
        let mut again = Message::of(matter.clone());
        let mut all = Parts::default();
        let mut changed = false;
        let mut end = most;
        let mut joined: Vec<Part> = Vec::new();
        let mut left = Parts::from(first);
        let mut message = self.clone();
        let mut message = self.clone();
        let mut message = self.clone();
        let mut named: Vec<&str> = Vec::new();
        let mut names: Vec<String> = names.into_iter().collect();
        let mut parts = $crate::message::Parts::default();
        let mut text = parts(sentence);
        let mut why = self.clone();
        let name = path[..ends.skip(1).find(is_one)?].rfind('.')? + 1;
        let none = Vec::new();
        let nothing = More::default();
        let parts = parts.into();
        let parts = parts.into();
        let parts = self.found().iter().chain(self.advice().unwrap_or(&[]));
        let parts = |parts: &[Part]| -> String {
        let path = &self.placed(path);
        let plain = |parts: &Parts| {
        let plainly = &mut self.more.get_or_insert_default().plainly;
        let plainly = self.more.as_ref().map_or(&none, |more| &more.plainly);
        let plainly = self.more.iter().flat_map(|more| &more.plainly);
        let raising = self.more.as_ref().map_or([false; 2], |more| more.raising);
        let reading_of = |text: &String| {
        let said = Part::AsPrinted(format!("{said}: "));
        let shown = match self.found.0.first() {
        let Some(matter) = &more.typed.matter else {
        let Some(more) = &mut self.more else { return };
        let Some(more) = &self.more else { return };
        let Some(Part::AsPrinted(had)) = self.found.0.first() else {
        let Some(Part::AsPrinted(had)) = self.found.0.first_mut() else {
        let Some(Part::AsPrinted(had)) = self.found.0.first_mut() else {
        let taken = std::cell::RefCell::new(vec![false; plainly.len()]);
        let wanted = term(part);
        let why = self.why.by(&self.mounts);
        let written = match behind_package {
        let written = |name: &str| crate::names::written(name).into_owned();
        levels: Option<&str>,
        library: String,
        library: String,
        limit: crate::elab::error::Limit,
        LOOKS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        LOOKS_WITH_AN_ADDITION.fetch_add(
        match &mut self.more.get_or_insert_default().advice {
        match &self.why {
        match &why {
        match (doors.is_empty(), doors.iter().all(|door| door.only_adds())) {
        match its_own {
        match levels {
        match part {
        match plainly.iter_mut().find(|(was, _)| *was == had) {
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
        match self {
        match self {
        match self.covers(path.split('.').next().unwrap_or(path)) {
        match self.remedy() {
        match self.said {
        match stopped.limit {
        matches!(
        matches!(
        matches!(
        matches!(self, Part::Term(t) | Part::Clipped(t, _) if t.shows_a_call_that_was_read())
        matter: crate::matter::Matter,
        may_lack_a_mod_line: bool,
        MayDo(a),
        message
        message
        message
        Message {
        Message {
        Message {
        message.audit();
        message.found = message.found.with_strings_joined();
        message.found = plain(&self.found);
        message: &Message,
        Message::of(crate::matter::scope::Finding::ImportRefused {
        message_placing(message, &|place| part(&Part::Place(*place)).into_owned())
        message_spelling(message, &|part| match part {
        module: Option<String>,
        module: String,
        module: String,
        module: String,
        module: String,
        named
        named_from: Option<&str>,
        named_from: Option<String>,
        names.dedup();
        names.sort_unstable();
        names: Vec<String>,
        note_an_audit(format_args!(
        NotHad(a),
        Notion(a),
        of_the_child: Option<String>,
        of_the_parent: String,
        on: Vec<String>,
        OwnScope(names, Default::default())
        OwnScope(self.0, mounts.clone())
        parent: &str,
        parent: String,
        parent: String,
        parent: String,
        parent: String,
        part.clone().into()
        Part::from(import).into()
        Part::from(not_had).into()
        Part::from(notion).into()
        Part::from(refused).into()
        Part::Import(Box::new(import))
        Part::ImportRefused(Box::new(refused))
        Part::NotHad(Box::new(not_had))
        Part::Notion(notion)
        Part::Place(place)
        Part::Place(place).into()
        Part::Term(term.into())
        Part::Unsorted(unsorted)
        Part::Unsorted(unsorted).into()
        parts
        Parts(joined)
        Parts(vec![part])
        parts.clone()
        parts.filter_map(|part| match part {
        parts.into_iter().any(|at| text[at] == *wanted)
        parts.iter().map(part).collect()
        Parts::from(found).into()
        Parts::from(unsorted).into()
        Parts::from(unsorted).into()
        path: &str,
        perhaps.put(to)?;
        Place {
        Place {
        Place(a),
        Plain,
        Plain,
        plainly.put(to)?;
        Prepend,
        Print(match self {
        raising.put(to)?;
        ReadsPlainly,
        room: antt_text::show::Room,
        room: antt_text::show::Room,
        said.push(words(": "));
        self
        self
        self
        self
        self
        self.0
        self.0.extend(more.into().0);
        self.0.iter().all(|part| match part {
        self.1.written(path).into_owned()
        self.advise(advice);
        self.advise_perhaps(Parts(advice));
        self.append(Part::AsPrinted(line.clone()));
        self.at
        self.begin_as_printed(clause, String::new());
        self.by_the_path(text)
        self.drop_the_hints(|may| may.on_natives);
        self.drop_the_hints(|may| may.on_unfolding);
        self.error.words().into_owned()
        self.found == other.found
        self.found.0.insert(at, Part::AsPrinted(remark.clone()));
        self.found.0.insert(at, Part::AsPrinted(String::new()));
        self.found.0.insert(at, said);
        self.found.0.splice(0..0, parts.0);
        self.found.0.splice(at..at, hint.0);
        self.found.0.splice(at..at, said.0);
        self.found.as_slice()
        self.found.push("!");
        self.found.push(parts);
        self.found.spell_the_imports(scope);
        self.module_as = Some(name.to_string());
        self.more
        self.more.as_ref().is_some_and(|more| more.perhaps)
        self.more.as_ref().map_or(&[], |more| &more.plainly)
        self.more.as_ref()?.host
        self.more.as_ref()?.typed.matter.as_ref()
        self.more.get_or_insert_default().host = Some(handle);
        self.more.get_or_insert_default().perhaps |= first;
        self.more.get_or_insert_default().raising[limit as usize] = true;
        self.name_as = Some(new.to_string());
        self.path = path.to_string();
        self.path_is_text = true;
        self.reads_plainly(line, String::new());
        self.reads_plainly(remark, String::new());
        self.reads_plainly(String::new(), format!("{plain}: "));
        self.renamed = Some(name.to_string());
        self.touch(Door::AddAside);
        self.touch(Door::AddAsPrinted);
        self.touch(Door::AddComputed);
        self.touch(Door::Advise);
        self.touch(Door::DropTheHintsOnUnfolding);
        self.touch(Door::ReadsPlainly);
        self.touch(Door::ShowInstead);
        self.touch(Door::ShowInstead);
        self.with_the_remedy(self.finding())
        self::term(&term.with_numerals_written_out())
        ShowInstead,
        Some(advice.as_slice())
        Some(crate::names::written(&path[name..]).into_owned())
        Some(left)
        Some(More {
        SpeaksOfRaising,
        spelled: &dyn Fn(&Part) -> Option<String>,
        t.nodes()
        Term(a),
        term: &antt_text::show::Term,
        term: &antt_text::show::Term,
        text
        text + &parts(lines)
        ToDo(a),
        true => format!(
        typed.put(to)
        Unsorted(a),
        unsorted.to_string().into()
        use antt_text::show::Node;
        use crate::matter::Datum;
        use crate::matter::{Added, Datum};
        use crate::wire::Wire;
        use std::io::Write;
        while !text.is_char_boundary(end) {
        why
        WhyNot::AtTheTop {
        WhyNot::InWords {
        WhyNot::InWords {
        WhyNot::NoChildToGiveSyntax {
        WhyNot::NoPlugin {
        WhyNot::NoSuchBeginning {
        WhyNot::NoSuchName {
        WhyNot::NotPassedOn {
        WhyNot::NotUsable {
        WhyNot::Private {
        WhyNot::Stopped {
        WithoutTheAdvice,
        Words(a),
        words: String,
        words: String,
        words: String,
        {
        {
        {
        {
        {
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
        } = mine;
        } = self
        } = why
        } else if !shown.is_empty() {
        })
        })
        })
        })
        })
        })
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
    #[must_use]
    #[must_use]
    #[must_use]
    #[must_use]
    #[must_use]
    #[must_use]
    #[must_use]
    #[must_use]
    #[must_use]
    #[must_use]
    #[must_use]
    #[must_use]
    #[must_use]
    #[must_use]
    ($($piece:expr),+ $(,)?) => {{
    ) -> Import {
    ) -> Message {
    ) -> Option<antt_text::show::ByShape> {
    ) -> Option<Vec<String>> {
    ) -> String {
    ) -> T {
    ) -> WhyNot {
    ///
    /// "; `--step-limit N` sets the step limit", or nothing. A limit's own sentence names no flag. The command says this itself, after
    /// "module `M` is private to …", "module `M`: …" ([`WhyNot::said_of`])
    /// "module `M` is private to …", or "module `M`: import cycle: …" ([`WhyNot::goes_on`]).
    /// "the module `M` cannot be had: …"
    /// ([`antt_syntax::the_commands_flags`]). Another program that runs antt says how its user sets them, or nothing.
    /// ([`crate::elab::error::ElabError::lines_of_what_was_found`]), and holds the pieces of advice against each other by `==`. An aside that was put after the advice
    /// ([`crate::matter::Added::HintsOnUnfoldingDropped`]), so the two are read together.
    /// ([`crate::matter::Wording::speaks_of_raising`]).
    /// ([`crate::plugin::Refusal::with`]).
    /// ([`crate::report::laid_out`]).
    /// ([`ImportRefused`]). antt spells it in its own words, which speak of libraries, `mod` lines and plug-ins. A front end whose authors know none of those goes by the data, and says it
    /// ([`Message::a_trial_bore_the_hint_out`]); none, if it advises something else
    /// ([`Message::add_aside`]) is no advice: it stays, after what was found, where it stands in a message that advises nothing. [`Message::advice`] holds it as well: so two pieces of
    /// ([`Message::plain`]); an empty reading: the string is left out
    /// ([`super::Place::at`]) back to that file.
    /// (`A.B` for `lib.A.B` in the library `lib`), and has no marks of an escape (`esc.of` for `esc.«of»`). With [`WhyNot::NoSuchName`] it goes on through the rows that denote modules, up to
    /// (`antt_text::show::lines_by_shape`).
    /// (`antt_text::show::Term::in_full_with_whole_operators_kept`).
    /// (`first` may come with the marks of an escape, as a text writes it; the names are kept without them.)
    /// (boxed to keep every error that holds a message small)
    /// [`antt_text::show::Term::plain`], of a term: for whoever reads the print in the term's stead.
    /// [`antt_text::show::Term::shows_a_call_that_was_read`], of a term.
    /// [`crate::elab::error::ElabError::in_the_call_of`].
    /// [`crate::plugin::Plugin::module`]), so how they join the module's name is not known, and goes by their first word ([`begin_with_a_verb`]).
    /// [`ElabError::words`](crate::elab::error::ElabError::words) of the error. (A function of its own, and not written out in [`WhyNot::finding`]: it is the one step in the cycle of
    /// [`Message::add_as_printed`] for a clause `said` that is made of words and terms, which every front end shows.
    /// [`Message::advice_may_not_bear`]
    /// [`Message::advise`] with advice that may not bear on what was found; it may be put as a question. Where the message has advice already, that
    /// [`Message::hosts`]
    /// [`Message::of`]'s message: what [`crate::matter::Wording::done`] gave, and the matter that it was made of.
    /// [`Message::raising`], by [`RunLimit::ALL`]'s order
    /// [`Message::spell_the_imports`], of these parts.
    /// [`message`] with each part spelled as `spelled` spells it, and as antt does where that gives `None`. For a front end that writes a place ([`message_placing`]), an advised
    /// [`message`] with each place written as `written` writes it. For a front end that made the text from a file of its user's:
    /// [`OwnScope::spell_refusal`]), which is asked for only if there is one. A line's spelling is kept in the line ([`Import::behind_package`]) and is settled here, late, because what the
    /// [`OwnScope::spell_refusal`], by the scope that `scope` gives, which is asked for only if the refusal says how the module is written.
    /// [`Parts::with_strings_joined`] of what was found and of the advice. A message in which some string has a plain reading is given as it is: [`Message::plain`] knows such a
    /// [`Self::add_a_line`] of a clause (no end punctuation) that goes before what was found.
    /// [`Self::add_a_line`] of a remark, which begins with a dash and stands before any further line.
    /// [`Self::add_as_printed`] of a clause of which nothing is shown.
    /// [`Self::by_the_path`] for a path as an author wrote it ([`Self::path_is_text`]).
    /// [`Self::with_every_implicit_written`], and with no fold (`antt_text::show::Term::with_no_fold`).
    /// [`term`] with each number written out in its constructors, as `antt nf` and `antt type` show a term.
    /// [`term`]'s text filled over lines, if nothing is left out of it and it fits the room so (`antt_text::show::lines_filled`).
    /// [`term`]'s text laid out by the shape of the type's proofs, if it is a function type or a product, or too wide for a line and can be broken whole
    /// [`term`], for a term of a message. One that was written out only so far (`elab::read_back_as_far_as_it_goes`) is printed up to the first part that was not reached,
    /// [`WhyNot::AtTheTop`]
    /// [`WhyNot::NoChildToGiveSyntax`]
    /// [`WhyNot::NoPlugin`]
    /// [`WhyNot::NoSuchBeginning`]
    /// [`WhyNot::NoSuchName`]
    /// [`WhyNot::NotPassedOn`]
    /// [`WhyNot::NotUsable`]
    /// [`WhyNot::Private`]
    /// [`WhyNot::Stopped`], with `by` worked out from `bottom`'s error ([`StoppedBy::of`]). antt's own reasons always agree with that: a module hands its import's `bottom` up only where the
    /// `[unfoldable] [pub] use …`
    /// `c` itself.
    /// `finding`, which says what is wrong, and then [`WhyNot::remedy`], if there is one: after a colon, but in [`WhyNot::NoPlugin`]'s sentence after a semicolon, as it was always written.
    /// `from M use a as b`: the new name of the one name that the line brings in, as a table spells it
    /// `from module use name as new` ([`Self::name_as`])
    /// `from module use name`
    /// `from path use names` or `from path {levels} use names`: a line that a print supposes.
    /// `InWords` is listed though one such reason, that a module has not had its turn yet, is not so held; no path of a text is known to meet it.
    /// `items` with `between` between each two: what `join` is for strings.
    /// `let`". It comes after any advice there already is.
    /// `module` was found, and its check stopped before its end: at an error of its own, or at an import whose check had stopped. `bottom` says where it began. However long the chain of
    /// `module` was had, and has no `name` that the importer can name. It need not be the module that the line's path begins with: the path may go on through a row that denotes a
    /// `other` are held against each other in one message, and `alike` says whether two prints fail to show the difference that the
    /// `parent` has no child `child`. Said of a module that is named whole, as a host names one.
    /// `parent` is a module with children and no text, and the path goes on below it with `child`. That is no child of it that can be had, and no name of it either: a module with no
    /// `path` already: `use L.Mid.AA`, where `L.Mid` passes `L.A` on as `AA`, has `AA` here. `None`: the line brings names, or says no more than its path. (Never beside `renamed`.)
    /// `path` as the text writes it, if it goes through a named block of the text, whose whole name is among the names: from the block's name on.
    /// `path` is text as an author wrote it, with whatever marks it has, and antt's line repeats it as it is. It may apply the module, `(a.b {ℓ} t)`, or be `(a.b …)`, where the author is to
    /// `plain`: made of the plain prints, which is what the message reads plainly ([`Message::plain`]). Where both are empty, nothing is done.
    /// `plain`; empty: it is not there.
    /// `plainly`, `raising`: what a message that the matter holds has brought ([`crate::matter::Wording::held`]); in `raising` also what the wording itself has noted
    /// `text` cut after at most `most` bytes, at a character boundary, with `…` for the rest.
    /// `use M as X`: the name under which the line brings the module in. It is a stand-in, `X` or `…`: the sentence around it says that the author chooses a name that is free
    /// `use module as name`, for a stand-in ([`Self::renamed`])
    /// `use module`
    /// A `pub use` line names `module`, which is `parent.child` and private to `parent`.
    /// a bug of antt's
    /// A clause about antt's own print of two terms: where the two first differ as printed, or what
    /// A hint that may not bear on this refusal: it names something that the text mentions, that the printed terms show, or that a type is stuck on. In lines it comes
    /// A hint that says what to write or do, kept among what was found and not set apart with [`Message::advise`], so that the one line
    /// a hint was borne out by a trial: what may help became what to do
    /// a limit of the run: nothing was found wrong
    /// A line of a file that imports: antt's "`use` line", or with `plural` "`use` lines".
    /// A line of antt's own print after what was found. It rests on reads that no record lists, so a note that quotes the refusal leaves it out.
    /// A line that the message advises to add to the file, which brings in a module or some of its names ([`Import`]). antt spells it as a `use` line. A front end whose
    /// A maker, for whoever builds one outside antt: see [`WhyNot::private`] and the makers beside it.
    /// a message that it may have cut short.
    /// A module that stands in the way of a path in a term, or on a line that names a thing by a path, with why the file cannot have it ([`NotHad`]). (Boxed: see below.)
    /// A place in the same text as the error's own span: for an error in a module's report, the
    /// A reason in the words of a resolver or of a plug-in, of the module `module` if the path was given a name. They come as a string ([`crate::session::Modules::read`],
    /// A reason of antt's own that is a sentence by itself.
    /// a term gave way to the same term computed
    /// A term of which the sentence wants a reminder and not the whole: antt's own spelling shows at most so many bytes of its print, and then `…`.
    /// A term or a type, copied out of the arena with its names chosen
    /// A term, in the core text format with names, projections, tuples and implicit arguments written as the surface language
    /// A thing of antt's own syntax that the sentence names in passing, as "a `use` line" ([`Notion`]). antt spells it in its own words. A front end whose files have another thing in
    /// A ticket is one place.
    /// A trial run with the definitions `unfolded` added to the `unfolding` line was refused no more. A hint of this message that advises to
    /// Adds `advice`: an imperative clause with no capital and no full stop, such as "use a typed
    /// advice may differ in an aside alone, and whoever prints both this and the advice prints the aside twice.
    /// after what is known. (Boxed: see below.)
    /// against new ([`crate::elab::error::ElabError::of_checked`]); and for a field that no word shows, by a test of that variant alone.
    /// already.) For holding two messages against each other by what they are about, and for a note that quotes a refusal and may stay with what is
    /// an error in its text, or in an import of it
    /// and so is what a path constructor or a λ over dimensions has from the type that is expected of it.
    /// and the mark for that: what follows would be brackets and more such marks.
    /// antt met a limit of the run on its way to `module`, and does not know whether it can be had. Nothing is found wrong with the line or with any text: a file that stops here was
    /// antt's line and column are those of the text that it was handed, and the front end can carry the range
    /// antt's line writes `package.` before `path`: in the file that the line is advised for, something nearer than the libraries is spelled like the path's first name.
    /// antt's own print of this part, for antt to look at ([`Print`]).
    /// antt's own words for it.
    /// antt's sentence without what it advises ([`WhyNot::remedy`]): for a front end that gives its own advice after it. (Not [`Message::finding`], which is all that a message found, this
    /// antt's sentence.
    /// antt's words for the reason, as they stand after "module `M`: ": what is wrong ([`WhyNot::finding`]) and then what to do about it ([`WhyNot::remedy`]).
    /// antt's words.
    /// Any other reason, in words alone: antt's own, or those of a resolver or a plug-in ([`WhyNot::in_the_words_of_a_resolver`]).
    /// as [`ImportRefused::mounts`]
    /// as data, from a host or a plug-in: a stated `use` line or import
    /// begins with the part `AsPrinted(first)` (`first` ends in ": "), `said` goes right after it
    /// constructors of one spelling come out behind their types. If a rule has a hole, the reader gets a longer message in place of two
    /// Does `change`, and notes it as `added`, so that its calls do not count as unseen changes. Where `change` changed nothing, nothing is noted; where `added` gives `None`,
    /// dots. None: the line brings in the module itself, `use M`
    /// Each `use` line that the message advises, and each path that a refusal of an import says to write, is spelled for the text whose own scope is `scope` ([`OwnScope::spell`],
    /// Each entry of [`Message::added`], for code that has come to know more of a datum in it THAT NO WORD IS MADE OF: the audit replays the entries, and holds the words to them.
    /// English and its punctuation, backticks included, with no syntax of any language in it
    /// error code, the thing that it is about. antt stores the handle and hands it back with the message, wherever the message goes whole, and does nothing else with it: no
    /// Every call that changes a finished message says so by this. A call that can turn out to change nothing (nothing was given; there was no hint to take out; the plain reading
    /// files import otherwise spells it its own way ([`antt_syntax::message_spelling`]), or says that the module cannot be imported there. (Boxed: see below.)
    /// For a note, under which no `use` line stands: [`Self::plain`], if the term supposes one.
    /// For a test of the audit: changes the words as no call of this file does, without [`Self::touch`].
    /// For a text for which libraries stand at `mounts`.
    /// From here on the message is known to its host as `handle` ([`Message::hosts`]), whatever it was known as before. A plug-in gives the handle with its refusal
    /// Has antt's line for `import` written so. (A path that is an author's own text is repeated as it is.)
    /// Has the refusal `why` of a path of the text say how the module is written there, where it says that ([`WhyNot::AtTheTop`]).
    /// hints were taken out again
    /// holds a message in its turn ([`crate::matter::HeldMessage`]). The words stay.
    /// holds no [`Bottom`].
    /// How a term's names are written, and its records' labels.
    /// How the words stand to the matter now. (Of a message with no matter: [`Since::Whole`], of nothing.)
    /// If what was found begins with the part `AsPrinted(first)`, which ends in ": " to stand before the sentence: it now ends in "; ", since another clause is to follow
    /// import ([`Part::Import`]), the refusal of an import ([`Part::ImportRefused`]), a thing of antt's syntax that a sentence names ([`Part::Notion`]) or a term otherwise than antt.
    /// imports between the two, the reason holds the error once, and every importer on the chain shares it. So a refusal for this reason always passes on the error
    /// in a text, behind `package.`: `use package.Top.{x}`
    /// in a text, with nothing before it: `use Top.{x}`
    /// in their terms ([`antt_syntax::message_spelling`]). (Boxed: see below.)
    /// instead, the two joined by "; ".
    /// is empty and stands at the range's end, one past its last character.
    /// is the reading) says so only where it has changed something. `advise`, `reads_plainly`, `add_as_printed` and `add_computed` always change something.
    /// it is then that path.)
    /// it, and so does its plain reading, if it has one of its own ([`Self::reads_plainly`]). Where the other clause goes.
    /// its column, counted from 1 in code points
    /// its own advice after [`WhyNot::finding`].
    /// its place spells that ([`antt_syntax::message_spelling`]), and need not look for antt's words in a sentence.
    /// leads as before, and this follows it.
    /// leaves it out.
    /// library, which would be told otherwise, and no library that the importer may name: its own, or one that its library declares as a dependency.
    /// lines that import
    /// message is about. If the two are alike as they are, and are not alike in full, they are replaced by those fuller prints: so two
    /// module (`pub use lib.B as BB`). `name` is as antt keeps a name: [`crate::names::written`] writes it as a text does.
    /// module's text
    /// name is read in the importer's own scope and then among the libraries. From the importer the module is `library.first`.
    /// not judged, and neither was what imports it.
    /// Notes that the message speaks of raising `limit`.
    /// nothing else in which a part can stand. In the message each refusal of an import that was itself stopped is put into antt's words, and so is each stopped module that bars a path. (Such a
    /// Nothing is then found wrong with any text.
    /// of another module than the one that it stands in: `bottom.module()`, whose own report has it.
    /// of the matter and of those, and the two must be EQUAL: parts, plain readings, advice, whether it may not bear, the limits spoken of.
    /// one (`g x` in `f g x`; `n` in `{n = 0}`). Both must have been printed by one assignment of names.
    /// one line that imports
    /// one string of words and antt's syntax, as [`Part::ToDo`]'s
    /// one that names too few, since to follow it is not what was tried, and one on something else, since the run showed nothing of it.
    /// only a bug produces ([`ElabError::blames_antt`](crate::elab::error::ElabError::blames_antt)); else errors.
    /// otherwise after what was found. Does nothing if either already ends with `aside`.
    /// parts that were made of them: the data say what the words say.
    /// place, whatever `prefix` is.
    /// Printed as one string the message reads as before: only the order of its lines changes.
    /// process to another, so the handle need mean something in this run only.
    /// Puts `advice` before the advice that there is, and marks all of it as advice that may not bear on what was found.
    /// Puts `aside` on a line of its own after everything else: after the advice if there is any,
    /// Puts `hint` into what was found, before the first hint that stands there, or at the end.
    /// Puts `instead` wherever `part` stands in what was found.
    /// Puts `parts` after what was found.
    /// Puts `parts` before what was found.
    /// Puts `shown`, a clause as for [`Self::begin_as_printed`], in the place of the one that what was found begins with, or before what was found. The plain reading stays.
    /// Puts before what was found a clause about antt's own print of two terms (`report::where_they_differ`). `shown`: the clause made of the two prints as the sentence shows them;
    /// Puts the clause `said` (no end punctuation) at the front of what was found. If what was found
    /// refusal stands there where the module has a cause of its own beside it.) The held message has no matter ([`Message::matter`]), since a matter can hold parts. By the three together the held error holds no `Bottom` in its turn. All else that `stopped` has, the module's own report has.
    /// same cause stopped both.
    /// saved.
    /// sentence's advice too.)
    /// shown prints replaced by its plain reading ([`Message::reads_plainly`]). (A string that was made of a part's print, [`Part::print`], is plain
    /// something back: [`Message::added`] has what of that is data, and is read with the matter; [`Message::since`] tells whether that is all.
    /// Something that the matter holds was taken back or is said otherwise, and no entry of [`Message::added`] says so: the words go before the matter.
    /// stays as it was. One string of words and antt's syntax. It is printed where it stands on one line, and first in lines
    /// stays. (Of a message with no matter nothing is noted.)
    /// string again as a WHOLE part, so there it does matter where a string ends.
    /// such string ends and the next begins. No other class of part is joined.
    /// Takes out each hint that says of definitions that they do not unfold here ([`MayDo::on_unfolding`]).
    /// Takes out only the hint that native operations do not unfold here ([`MayDo::on_natives`]).
    /// Takes the matter away, with what was noted of it since: for a message that is held and whose matter
    /// text covers is known only when all of it has been read. So the advised lines that the matter and its entries hold are spelled here too, by the same functions as the
    /// text has none.
    /// text writes it by [`crate::names::written`], which escapes `in`). One may be a path of such names, `N.s`: the member `s` of the item `N`, which is brought in as `s`; it is cut at its
    /// texts that read alike. The net does not reach what an exception leaves out: a full print leaves
    /// That has the names `names`, each plain, as a module's name is kept.
    /// that out as well, since the surface language cannot write it.
    /// that tells of several refusals which advise the same, and wants to say that once: it lays each out without the advice
    /// The `antt` command's flag for each limit that `message` speaks of raising ([`Message::raising`]), to stand after the message's first line:
    /// The advice may not bear on what was found ([`Message::advise_perhaps`]). In lines it then comes after what is known, as a [`Part::MayDo`] does.
    /// The calls that have changed the message since it was made of its matter, in ways that are not data, in order.
    /// The chain of stops began in `module`, with `stopped`. The held error is a fresh one, which keeps of `stopped` its kind, its place, the limit that raised it and its message (a host's handle with it), and
    /// The clause about antt's own print of two terms that what was found begins with, if it begins with one (`report::where_they_differ`).
    /// The definitions, by their whole names and each once, that this message's hints advise to unfold ([`MayDo::unfolds`]).
    /// the definitions, by their whole names, that the hint advises to unfold, which a trial run can test
    /// The error that stopped it ([`Bottom::new`] says what of it). Its span is a place in that module's text.
    /// the first part alone. So unlike a string's `strip_prefix` it gives `None` for an empty run and for one that begins with a term or a
    /// the functions that render words which `tools/recursion-audit/allowed.txt` can name by itself.)
    /// the hint says of definitions that they do not unfold where the refusal was made, or goes by that (the one on `omega`'s proofs). It is taken out again where that is found not to bear on
    /// The host's own name for this refusal, if the host gave it one ([`Message::of_the_hosts`]): whatever the host knows of the refusal that its words do not say as data, an
    /// the importer, whose import of `module` would close the cycle. None stands twice. Where `module` reaches the importer by several ways, `on` is one of them. `words` name all of
    /// The limit of the run for want of which the module cannot be had, if that is the reason: antt met it on the way to the module, or it stopped the module or one that it rests on.
    /// The limits of the run that the message speaks of raising. The `antt` command names its flag for each after the message
    /// The line brings syntax from `parent.child`, and `parent` has no such child.
    /// The line brings syntax, and no plug-in is registered for `root`, the first name of the path as it is written.
    /// The line brings the module in under `name`, a name ([`Self::module_as`])
    /// the line is marked `pub`
    /// the line is marked `unfoldable`
    /// the line of the range's start, counted from 1; 0 for a ticket
    /// The message as it reads where no eliminator is shown as a call: each of its terms [`Part::plain`], and each string that was made of
    /// the message without what it advises, which the matter still holds
    /// The module `parent.child` is there, and is private to `parent` and the modules below it.
    /// the module as the line names it: the beginning of the `use` path at which the walk down the tree of modules ended, or the name that a host's line states. It may be short
    /// the module that has no such name. For the whole path, as far as antt knows it: [`WhyNot::module`]
    /// the module that the line stands in, by its whole name. `None`: a text that was given no name; and the lexer's and the formatter's refusal, which are not told it
    /// the module's whole name
    /// The module's whole name.
    /// the module's whole path, as the session names the module. (Where a text that a front end hands over names a path that no line brings, antt does not know the module:
    /// The name under which the line brings the module in, where antt states that: a name, as the leaf that was refused has it, and no stand-in. antt's line says `as N` unless that is the last name of
    /// the names that the line brings in, `from M use a`, each as the module's table spells it ([`crate::names::Name::of_canonical`] reads it; a front end that pastes it into antt's
    /// The net under the rules by which a print leaves something out. `one` and
    /// the one that a [`Bottom`] holds; or it is held by a finding with its words alone ([`crate::matter::HeldMessage`]); or a place in `elab/shows/matches_sem` tells the error as antt's own fault. Later code may have added to the words, or taken
    /// The part `shown`, a string of this message, was made of prints in which eliminators are shown as calls. With none shown it reads
    /// The part holds the whole term: a front end cuts its own print as it sees fit, and the report lists the term whole.
    /// The path `path`, from a library's name on, as a new `use` line of the text writes it: behind `package.` exactly where the text's own scope covers its first name.
    /// the path by which antt's line names the module, from a library's name on: the whole path, or that of a row which passes the module on
    /// The path names a module that no library can have, for the reason `why` ([`crate::project::Project::usable_module`]): so `c.c.M`, a module at the top of `c` that is spelled like
    /// The path's first name is `first`, a module at the top of `library`, the importer's own library. It is in scope in the text of that library's root alone, whose child it is: a first
    /// The path's first name is nothing in the importer's own scope (a child of it, a module that a `use` line of it brings), no module at the top of `library`, the importer's own
    /// The place `at`, a range of `src` on character boundaries, or a ticket; `lines` is `src`'s map.
    /// the plain reading: the words show no call, the matter's terms may
    /// The print as a string, for what holds strings and is no error's message: a note, a key of the report.
    /// The range `at` of `src`, which antt writes `3:1–3:20`: two places with a dash between. The first has the whole range; the second
    /// The range, in bytes of the text.
    /// The reasons for which modules on the paths of a text cannot be had ([`Part::NotHad`]), in what was found and in the advice.
    /// The refusal of an import: the sentence that says why a module which a `use` line or a host's import line names cannot be had, or does not give what the line asks of it
    /// the refusal, or where a note says the same ([`Message::drop_the_hints_on_unfolding`])
    /// The report's name for the kind of reason (s7 §7.2).
    /// The strings among the parts that read otherwise plainly, each with that reading ([`Message::reads_plainly`]).
    /// the strings among the parts that were made of prints in which eliminators are shown as calls, each with what it reads with none shown
    /// The term that this part quotes, unclipped. None of one that is clipped to less than a line: that only reminds of what was written, as in `cc`'s list of equations.
    /// The text of this part in a note: [`Self::with_whole_paths`], spelled.
    /// The whole path of the module that is meant, as far as antt knows it. Where the module is not there, it is the path that it would have.
    /// The words are what the matter and [`Message::added`] say, and no more. An entry of `added` can take something of the matter back
    /// them, or the two ends alone.
    /// themselves. (The sentence of a `use` line keeps its colon all the same: [`ImportRefused::finding`].)
    /// These without `prefix`, if the first of them is a string not yet split, or one that gives a hint, that begins with it. It looks at
    /// These, with each run of strings not yet split made one string, and empty ones left out: for a comparison of what two runs of parts say, to which it is nothing where one
    /// they compute to. It quotes pieces of that print, so a front end that prints terms its own way
    /// this is `Clause::DoNotUnfold`'s hint on native operations, which can go alone ([`Message::drop_the_hint_on_native_operations`])
    /// This message without what it advises ([`Message::advice`]): what was found, the hints that stand in it among that, and all else that the message holds. For a front end
    /// This message, with each refusal of an import that was itself stopped ([`WhyNot::Stopped`]), and each such module that bars a path, as one string of antt's words: it reads the same, and
    /// This part as a reminder of at most `most` bytes: a term as a [`Part::Clipped`]; words that stand for a term which is not shown, cut here and now.
    /// This part, a term that is shown because it did not pass its check, with nothing left out that the surface language can write
    /// This part, if it is a term, with nothing left out that the surface language can write (`antt_text::show::Term::with_every_implicit_written`).
    /// This reason, with each module as a text writes it for which libraries are mounted so. It is for words: [`WhyNot::words`] of it says what antt says.
    /// To import `module` here would close a cycle of imports. `on` has the modules on it, by their whole names, each before the one that it imports: the first is `module`, and the last is
    /// unfold all of those, and perhaps others, is borne out: to follow it is to do what the run did, or more. It becomes a [`Part::ToDo`]. Any other hint stays as it is:
    /// What antt advises to do about it, where its words set that apart. It speaks of `mod` lines, or of the program that embeds antt: a front end whose authors know neither gives
    /// What antt itself writes for the place of what a host built ([`super::Place`]).
    /// What goes between what was found and the advice, and between two pieces of advice.
    /// What is wrong, in antt's words, without [`WhyNot::remedy`].
    /// WHAT IT CANNOT: A WRONG FIELD. The words are held to the very value that they were made of. That a field is right is held where it shows in the words, by old words
    /// WHAT IT CATCHES: a call that changes a message and does not say so; words that are not repeatable; an addition whose replay differs from what was done.
    /// What stopped a module whose check ended at the error `stopped`, by that error's marks: a limit, if it names one (`ElabError::limit`); else a bug of antt's, if its kind is one that
    /// What the message says, as data: what was found, where it was found. `None`: the code that made the message is not converted yet (`crate::matter`); or the message is
    /// What to write instead, if the error advises anything.
    /// what was done cannot be said as data, and the message stays marked. On a message that an earlier change has marked the addition is noted all the same: it is true, and the mark
    /// what was done to it that `added` does not hold: by which calls, in order
    /// What was done to the message after it was made of its matter, as data, in order.
    /// what was done to the message since, as data, in order
    /// What was found and then the advice.
    /// What was found, in antt's syntax.
    /// What was found.
    /// Where [`AUDITED`], wherever a whole message is spelled (`antt_syntax::message_spelling`; not [`Message::finding`]): a message that was made of a matter, and changed since only in ways that are data ([`Message::added`]), is made again
    /// Where `token` stands.
    /// where libraries are mounted for that module: antt's words write each module as its text does
    /// Whether `first`, as the first name of a `use` path of the text with no `package.` before it, would not be read among the libraries.
    /// Whether `term` is a function type or a product, so that [`lines_by_shape`] has something to lay out.
    /// Whether a bug of antt's stopped the module, or one that it rests on.
    /// Whether a checked file is held to this reason, by what it states of the paths that failed (`not-had`). A reason that is not listed here stops a text that goes on from it.
    /// Whether a part of `t` was left out by a read-back whose steps were spent (`antt_terms::quote::LEFT_OUT`).
    /// Whether its own advice speaks of an `unfolding` line.
    /// Whether the text of `part` is the text of a part of `whole`: of one of its nodes, and not of a run of bytes that only reads like
    /// Whether the words finish a sentence that the module's name begins, "module `M` is private to …", and so can follow the name with no colon. Else they are a sentence by
    /// Whether these print as nothing: there is no part, or each is an empty string.
    /// Whether what it does only ADDS to what the message said. The others take something back or say it otherwise.
    /// Whoever makes an import leaves it false, but for a host's leaf behind `package.` and a line that a print supposes: it is settled in one place, when the file has been read (`Message::spell_the_imports`)
    /// With the module named by `path` in antt's line ([`Self::path`]).
    /// word, verdict, key or record hangs on it, and two messages that differ in it alone are equal. An error that has one is not kept in the cache, nor handed from one
    /// Words and antt's syntax in one string, from code not yet split into parts
    /// Words were added that are not data: the matter is true, and is not all.
    /// write the arguments: the line drops these parentheses. (For antt's own line; a front end goes by `module`.)
    /// writes them; an implicit argument or a level group that the rest of the text determines is left out,
    ["is ", "has ", "not found"]
    ABug,
    AddAside,
    AddAsPrinted,
    AddComputed,
    added: Vec<crate::matter::Added>,
    advice: Option<Parts>,
    Advise,
    ALimit,
    Append,
    AsData,
    AsPrinted(String),
    at: Span,
    AtALimit {
    AtALimit { module, limit, words },
    ATrialBoreTheHintOut,
    AtTheTop {
    AtTheTop { first, library, came, behind_package },
    BehindPackage,
    ByItsName,
    CannotBeHad,
    Clipped(std::sync::Arc<antt_text::show::Term>, u32),
    column: u32,
    Cycle {
    Cycle { module, words, on, may_lack_a_mod_line },
    DropTheHintsOnUnfolding,
    enum Door {
    enum Part {
    enum PathCame {
    enum SaidOfAModule {
    enum StoppedBy {
    error: crate::elab::error::ElabError,
    Errors,
    fn another_clause_follows(&mut self, first: &str) -> usize {
    fn begun_at_a_block(&self, path: &str) -> Option<String> {
    fn deref(&self) -> &str {
    fn drop_the_hints(&mut self, which: fn(&MayDo) -> bool) {
    fn eq(&self, other: &Message) -> bool {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    fn from(found: Part) -> Message {
    fn from(found: Parts) -> Message {
    fn from(import: Import) -> Part {
    fn from(import: Import) -> Parts {
    fn from(message: Message) -> String {
    fn from(not_had: NotHad) -> Part {
    fn from(not_had: NotHad) -> Parts {
    fn from(notion: Notion) -> Part {
    fn from(notion: Notion) -> Parts {
    fn from(part: &Part) -> Parts {
    fn from(part: Part) -> Parts {
    fn from(parts: &Parts) -> Parts {
    fn from(place: Place) -> Part {
    fn from(place: Place) -> Parts {
    fn from(refused: ImportRefused) -> Message {
    fn from(refused: ImportRefused) -> Part {
    fn from(refused: ImportRefused) -> Parts {
    fn from(term: antt_text::show::Term) -> Part {
    fn from(unsorted: &str) -> Message {
    fn from(unsorted: &str) -> Parts {
    fn from(unsorted: String) -> Message {
    fn from(unsorted: String) -> Part {
    fn from(unsorted: String) -> Parts {
    fn only_adds(self) -> bool {
    fn placed(&self, path: &str) -> String {
    fn put(&self, to: &mut crate::wire::Out) -> Option<()> {
    fn take(from: &mut crate::wire::In<'_>) -> Option<More> {
    fn touch(&mut self, by: Door) {
    fn with_stopped_imports_in_words(&self) -> Message {
    fn with_the_remedy(&self, finding: String) -> String {
    fn words(&self) -> String {
    found: Parts,
    HintBeforeTheOthers,
    host: Option<Handle>,
    if let Some(log) = std::env::var_os("ANTT_AUDIT_MATTER_LOG")
    Import(Box<Import>),
    ImportLine { plural: bool },
    ImportRefused(Box<ImportRefused>),
    InWords {
    InWords { module, words, goes_on },
    let parent = crate::names::written(parent);
    line: u32,
    match children_given {
    matter: Option<crate::matter::Matter>,
    MayDo(Box<MayDo>),
    Memory,
    module: String,
    more: Option<Box<More>>,
    NeitherChildNorName {
    NeitherChildNorName { parent, child, of_the_child, of_the_parent },
    NoChildToGiveSyntax { parent, child },
    NoChildToGiveSyntax { parent: String, child: String },
    NoPlugin { root },
    NoPlugin { root: String },
    NoSuchBeginning {
    NoSuchBeginning { first, library, children_given, behind_package },
    NoSuchChild {
    NoSuchChild { parent, child, children_given },
    NoSuchName { module, name },
    NoSuchName { module: String, name: String },
    NotHad(Box<NotHad>),
    Notion(Notion),
    NotPassedOn {
    NotPassedOn { module, parent, child },
    NotUsable { why },
    NotUsable { why: String },
    Part::Words(text.into())
    perhaps: bool,
    Place(Place),
    Plain,
    Plain,
    plainly: Vec<(String, String)>,
    Prepend,
    Private {
    Private { parent, child, named_from, children_given },
    pub behind_package: bool,
    pub const A_HOSTS_PLACE: &str = "a place that the front end knows";
    pub const ALL: [RunLimit; 2] = [RunLimit::Steps, RunLimit::Memory];
    pub const IMPORT_LINE: Notion = Notion::ImportLine { plural: false };
    pub const IMPORT_LINES: Notion = Notion::ImportLine { plural: true };
    pub fn added(&self) -> &[crate::matter::Added] {
    pub fn advice(&self) -> Option<&[Part]> {
    pub fn advise(&mut self, advice: impl Into<Parts>) {
    pub fn advise_perhaps(&mut self, advice: impl Into<Parts>) {
    pub fn append(&mut self, parts: impl Into<Parts>) {
    pub fn as_slice(&self) -> &[Part] {
    pub fn at(&self) -> Span {
    pub fn at_the_top(first: &str, library: &str, came: PathCame) -> WhyNot {
    pub fn by(&self, mounts: &antt_text::show::Mounts) -> WhyNot {
    pub fn by_the_path(mut self, path: &str) -> Import {
    pub fn by_the_path_as_written(mut self, text: &str) -> Import {
    pub fn changed_by(&self) -> &[Door] {
    pub fn clipped(self, most: u32) -> Part {
    pub fn clipped(text: &str, most: usize) -> String {
    pub fn error(&self) -> &crate::elab::error::ElabError {
    pub fn finding(&self) -> String {
    pub fn finding(&self) -> String {
    pub fn finding(&self) -> String {
    pub fn found(&self) -> &[Part] {
    pub fn goes_on(&self) -> bool {
    pub fn has_a_shape(term: &antt_text::show::Term) -> bool {
    pub fn hosts(&self) -> Option<Handle> {
    pub fn in_a_note(&self) -> String {
    pub fn in_the_words_of_a_resolver(module: Option<&str>, words: String) -> WhyNot {
    pub fn into_text(self) -> String {
    pub fn is_a_bug_of_antts(&self) -> bool {
    pub fn is_empty(&self) -> bool {
    pub fn joined(items: impl IntoIterator<Item = Parts>, between: &str) -> Parts {
    pub fn limit(&self) -> Option<crate::elab::error::Limit> {
    pub fn lines_by_shape(
    pub fn lines_filled(
    pub fn marked(mut self, public: bool, unfoldable: bool) -> Import {
    pub fn matter(&self) -> Option<&crate::matter::Matter> {
    pub fn message(message: &Message) -> String {
    pub fn message_placing(message: &Message, written: &dyn Fn(&super::Place) -> String) -> String {
    pub fn message_spelling(
    pub fn module(&self) -> &str {
    pub fn module(&self) -> Option<String> {
    pub fn module(module: &str) -> Import {
    pub fn module_as(mut self, name: &str) -> Import {
    pub fn name(&self) -> &'static str {
    pub fn name_as(mut self, new: &str) -> Import {
    pub fn new(module: &str, stopped: &crate::elab::error::ElabError) -> Bottom {
    pub fn new(src: &str, lines: &LineMap, at: Span) -> Place {
    pub fn new(written: &str, from: Option<&str>, why: WhyNot) -> ImportRefused {
    pub fn no_child_to_give_syntax(parent: &str, child: &str) -> WhyNot {
    pub fn no_plugin(root: &str) -> WhyNot {
    pub fn no_such_beginning(first: &str, library: &str, children_given: bool) -> WhyNot {
    pub fn no_such_name(module: &str, name: &str) -> WhyNot {
    pub fn not_passed_on(module: &str, parent: &str, child: &str) -> WhyNot {
    pub fn not_usable(why: &str) -> WhyNot {
    pub fn of(module: &str, name: &str) -> Import {
    pub fn of(stopped: &crate::elab::error::ElabError) -> StoppedBy {
    pub fn of_a_term_that_failed_its_check(self) -> Part {
    pub fn of_the_hosts(&mut self, handle: Handle) {
    pub fn part(part: &Part) -> std::borrow::Cow<'_, str> {
    pub fn parts(parts: &[Part]) -> String {
    pub fn plain(&self) -> Message {
    pub fn plain(&self) -> Part {
    pub fn prepend(&mut self, parts: impl Into<Parts>) {
    pub fn print(&self) -> Print {
    pub fn private(
    pub fn push(&mut self, more: impl Into<Parts>) {
    pub fn raising(&self) -> impl Iterator<Item = RunLimit> + '_ {
    pub fn range(src: &str, lines: &LineMap, at: Span) -> Parts {
    pub fn remedy(&self) -> Option<String> {
    pub fn renamed(mut self, name: &str) -> Import {
    pub fn said_of(&self, module: &str) -> String {
    pub fn shows(whole: &Part, part: &Part) -> bool {
    pub fn shows_a_call_that_was_read(&self) -> bool {
    pub fn since(&self) -> Since {
    pub fn speaks_of_raising(&mut self, limit: RunLimit) {
    pub fn stopped(module: &str, bottom: std::sync::Arc<Bottom>) -> WhyNot {
    pub fn tell_apart(one: &mut Part, other: &mut Part, alike: impl Fn(&Part, &Part) -> bool) {
    pub fn term(term: &antt_text::show::Term) -> String {
    pub fn term_in_constructors(term: &antt_text::show::Term) -> String {
    pub fn the_commands_flags(message: &Message) -> String {
    pub fn with_every_implicit_written(self) -> Part {
    pub fn with_whole_paths(&self) -> Part {
    pub fn without_the_advice(&self) -> Message {
    pub fn words(&self) -> String {
    pub fn words(&self) -> String {
    pub fn words(&self) -> String {
    pub fn words(self) -> &'static str {
    pub from: Option<String>,
    pub hint: String,
    pub module: String,
    pub module: String,
    pub module_as: Option<String>,
    pub mounts: antt_text::show::Mounts,
    pub mounts: antt_text::show::Mounts,
    pub name_as: Option<String>,
    pub names: Vec<String>,
    pub on_natives: bool,
    pub on_unfolding: bool,
    pub path: String,
    pub path_is_text: bool,
    pub public: bool,
    pub renamed: Option<String>,
    pub said: SaidOfAModule,
    pub unfoldable: bool,
    pub unfolds: Vec<String>,
    pub why: WhyNot,
    pub why: WhyNot,
    pub written: String,
    pub(crate) const LABELS: Option<NameWriter> = Some(crate::names::label);
    pub(crate) const NAMES: Option<NameWriter> = Some(crate::names::written);
    pub(crate) fn a_file_is_held_to_it(&self) -> bool {
    pub(crate) fn a_trial_bore_the_hint_out(&mut self, unfolded: &[&str]) {
    pub(crate) fn add_a_line(&mut self, line: String) {
    pub(crate) fn add_a_remark(&mut self, remark: String) {
    pub(crate) fn add_as_printed(&mut self, first: &str, said: &str) {
    pub(crate) fn add_aside(&mut self, aside: &str) {
    pub(crate) fn add_computed(&mut self, first: &str, mut said: Parts) {
    pub(crate) fn add_to_the_plain_reading(&mut self, first: &str, plain: &str) {
    pub(crate) fn adding<T>(
    pub(crate) fn advice_may_not_bear(&self) -> bool {
    pub(crate) fn advise_first(&mut self, advice: Vec<Part>) {
    pub(crate) fn advised_to_unfold(&self) -> Vec<&str> {
    pub(crate) fn advises_an_unfolding_line(&self) -> bool {
    pub(crate) fn among(self, mounts: &antt_text::show::Mounts) -> OwnScope {
    pub(crate) fn audit(&self) {
    pub(crate) fn begin_as_printed(&mut self, shown: String, plain: String) {
    pub(crate) fn begin_otherwise_as_printed(&mut self, shown: String) {
    pub(crate) fn begins_as_printed(&self) -> Option<String> {
    pub(crate) fn change_unseen(&mut self) {
    pub(crate) fn covers(&self, first: &str) -> bool {
    pub(crate) fn drop_the_hint_on_native_operations(&mut self) {
    pub(crate) fn drop_the_hints_on_unfolding(&mut self) {
    pub(crate) fn each_added(&mut self, anew: &mut dyn FnMut(&mut crate::matter::Added)) {
    pub(crate) fn forget_its_matter(&mut self) {
    pub(crate) fn hint_before_the_others(&mut self, hint: Parts) {
    pub(crate) fn holds_what_was_not_reached(t: &antt_text::show::Term) -> bool {
    pub(crate) fn in_full(self) -> Part {
    pub(crate) fn in_the_call_of(&mut self, tactic: impl FnOnce() -> crate::matter::NamedItem) {
    pub(crate) fn lead_with(&mut self, clause: String) {
    pub(crate) fn not_had(&self) -> impl Iterator<Item = &WhyNot> {
    pub(crate) fn of(names: impl IntoIterator<Item = String>) -> OwnScope {
    pub(crate) fn of(token: &crate::token::Token) -> Place {
    pub(crate) fn plain_readings(&self) -> &[(String, String)] {
    pub(crate) fn quoted_whole(&self) -> Option<Part> {
    pub(crate) fn reads_plainly(&mut self, shown: String, plain: String) {
    pub(crate) fn show_instead(&mut self, part: &Part, instead: &Part) {
    pub(crate) fn spell(&self, import: &mut Import) {
    pub(crate) fn spell_for<'s>(&mut self, scope: &dyn Fn() -> &'s OwnScope) {
    pub(crate) fn spell_refusal(&self, why: &mut WhyNot) {
    pub(crate) fn spell_the_imports<'s>(&mut self, scope: &dyn Fn() -> &'s OwnScope) {
    pub(crate) fn spell_the_imports<'s>(&mut self, scope: &dyn Fn() -> &'s OwnScope) {
    pub(crate) fn strip_prefix(&self, prefix: &str) -> Option<Parts> {
    pub(crate) fn supposed(
    pub(crate) fn whole(words: impl Into<String>) -> WhyNot {
    pub(crate) fn with_strings_joined(&self) -> Message {
    pub(crate) fn with_strings_joined(&self) -> Parts {
    pub(crate) fn worded(
    pub(crate) fn written(&self, path: &str) -> String {
    pub(super) const THEN: &str = "; ";
    pub(super) fn as_far_as_it_was_reached(t: &antt_text::show::Term) -> String {
    raising: [bool; 2],
    ReadsPlainly,
    SaysMore,
    SaysOther,
    ShowInstead,
    SpeaksOfRaising,
    std::sync::atomic::AtomicUsize::new(0);
    Steps,
    Stopped {
    Stopped { module, by, bottom },
    Term(std::sync::Arc<antt_text::show::Term>),
    ToDo(String),
    touched: Vec<Door>,
    type Target = str;
    typed: Typed,
    Unsorted(String),
    use antt_text::show::{NameWriter, Syntax::Surface};
    use super::{Message, Part};
    Whole,
    WithoutTheAdvice,
    words(antt_syntax::THEN)
    Words(std::borrow::Cow<'static, str>),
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
    }};
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Debug, Default)]
#[derive(Clone, Debug, Default)]
#[derive(Clone, Debug, Default, PartialEq, Eq)]
#[derive(Clone, Default)]
#[derive(Clone, PartialEq, Eq, Debug)]
#[derive(Clone, PartialEq, Eq, Debug)]
#[derive(Clone, PartialEq, Eq, Debug)]
#[derive(Clone, PartialEq, Eq, Debug)]
#[derive(Clone, PartialEq, Eq, Debug)]
#[derive(Clone, PartialEq, Eq, Debug)]
#[derive(Clone, PartialEq, Eq, Debug)]
#[derive(Clone, PartialEq, Eq, Debug)]
#[derive(Clone, PartialEq, Eq, Debug, Default)]
#[macro_export]
#[non_exhaustive]
#[non_exhaustive]
);
);
);
);
);
// (what a message holds beside what was found lies behind one pointer)
// Copyright 2026 Anthropic PBC
// Parts are built in stack frames before they go into a list. A variant that needs more than a string is boxed.
// SPDX-License-Identifier: Apache-2.0
//! A part has no `Display`: a term stays a term until its message is spelled.
//! error spells in its own syntax. [`antt_syntax`] is antt's. A part is English words, a term, a term of which only the beginning is shown, a place
//! in the text, an import that is advised, the refusal of an import, a notion of antt's syntax that a sentence names, a clause about antt's own print of two terms, a string not yet split into parts, or such a string that gives a hint.
//! What an error says, as data: a list of typed parts, which whoever shows the
///
///
///
///
///
///
/// # fn f(b: antt_elab::message::Bottom) {
/// # }
/// ([`antt_syntax::message_placing`]).
/// (`session::not_importable`).
/// (Public because [`crate::scope::Admit`] is handed one. Only antt makes and asks it.)
/// (with no `unsafe`), the fields are private and [`Bottom::new`] alone fills them (`tools/recursion-audit/allowed.txt` rests on that). To write one by hand does not compile:
/// [`A_CALL_THAT_WAS_READ`] where every lemma has its arguments already.
/// [`Message::changed_by`]: their callers always note the change as data ([`Message::adding`]). `AddComputed` reaches it only where the clause could not be noted.
/// [`Message::matter`], and whether the message was changed after it was made of that.
/// [`Part::Import`]'s line.
/// [`Part::ImportRefused`]'s refusal: of a `use` line, or of an import line that a host states as data.
/// [`Part::MayDo`]'s hint.
/// [`Part::NotHad`]: the loader looked for `module` because a text holds a path through it, and the file cannot have it. No `use` line is refused: the path is.
/// [`Part::Notion`]: what is named. The article or the word before it ("a", "no", "this") stands in the words around the part.
/// ```
/// ```compile_fail,E0451
/// `text` as words: for English made at run time, and for a front end's own message.
/// A call that changes a finished message in a way that is not (yet) data. (The list changes as such calls become data.) `ATrialBoreTheHintOut` and `DropTheHintsOnUnfolding` never reach
/// A limit of the run that whoever runs antt may set. The limit's own sentence calls it by its name, "the step limit" or "the memory
/// A message that has a host's own name is not carried: the handle need mean something only where it was given ([`Message::hosts`]).
/// A place in a text. antt prints it as a line and a column. A front end that handed antt an excerpt
/// A run of parts: what [`m!`](crate::m) makes.
/// a whole [`Message`] still has a `Display`.)
/// An error holds a message, a message may hold the refusal of an import or a module that bars a path ([`NotHad`]), and the reason of either holds a `Bottom`. So that this goes two levels deep and no deeper, whoever builds the values
/// An error whose message holds one is marked by the reason, where that says nothing against any text (`From<ScopeError> for ElabError`): with the limit that stopped the module, or as a bug
/// and which limits of the run it speaks of raising. A host's own refusal may hold the host's name for
/// antt's own conversion and not of a text, and it words each message that it looks at a second time: no release build pays for it, and none can panic by it.
/// antt's own print of a part, for antt itself to look at: to measure it, to hold it against another print, to look into it.
/// antt's own spelling of a message: what `antt check`, `antt report` and the language server print.
/// compile, and what a message quotes stays a part until the message is spelled ([`m!`](crate::m) keeps it). A term that was made into a string on the way is one that no front end can
/// Each panics where two things that should be equal are not.
/// each variant knows ([`WhyNot::goes_on`]); only of words from outside is the first word asked, and only here.
/// for it. The host knows it by its own handle ([`crate::session::ModuleReport::placed`] of [`Place::at`]), and prints it in its own way
/// Four more audits go by it: `ElabError::audit`, `ElabError::of_checked`, `Legend::of_checked` and `Legend::into_reason` (docs/elaborator/messages-as-data.md, section 7).
/// How a message's words stand to its matter ([`Message::since`]).
/// How a path came to antt ([`WhyNot::AtTheTop`]).
/// How antt's sentence tells of a [`NotHad`].
/// How many LOOKS [`Message::audit`] has taken in this process (one for each spelling of a message that it holds to its matter: a message that is spelled thrice counts
/// instead.
/// is a part, a reference to one, a run of parts, or a string, which is not yet split into parts.
/// it as well ([`Message::hosts`]).
/// It counts for nothing in `==`: two messages are equal if they say the same, whichever code made them ([`Message`]'s own `==` leaves it out). And of its inside it shows
/// It is no piece of a message. It has no `Display` and is no [`Parts`], and neither has a [`Part`] a `Display`: so a `format!` that is handed a term does not
/// It is the PLAIN print ([`Part::plain`]). antt holds prints against each other, measures them and looks into them to choose its words, and
/// let _ = antt_elab::message::Bottom { module: String::new(), ..b };
/// library is refused. It answers the one question that is asked of a `use` line which antt itself proposes for the text ([`OwnScope::spell`]).
/// limit", and names no flag: how it is set is for the program that runs antt to say.
/// Makers, for whoever builds a reason outside antt, as a front end's tests do. A maker keeps its signature when its variant gains a field, so a caller still compiles, where a literal
/// nothing in `{:?}`, which prints `typed: _`: `report::metavariables_shown_within` reads an error's `Debug` form for what its WORDS show.
/// of a larger file can map the range ([`Place::at`]) back and print the place in that file.
/// of antt's. So a right text that names such a module is not judged.
/// of modules, the graph of imports) and hands them to the scope checker ([`crate::scope::Available`]); the scope checker finds the rest at the line. Each field that holds a path holds it whole, as the
/// One line for a look of one of the audits, at the end of the file that `ANTT_AUDIT_MATTER_LOG` names, if it names one: so that an audit's reach is a count. The line goes out by one
/// One part of what an error says.
/// Or the place of what a host built, which stands in no text: a ticket ([`crate::names::NameTable::place`]). antt invents no line and column
/// refusal with a handle, with another, and with none. It follows that a message which holds nothing beside what was found is the same whether it has an empty box or no box.
/// session names the module. [`WhyNot::words`] has antt's words for each, and [`WhyNot::goes_on`] says how they join the module's name.
/// spell in its own syntax and no report can list. (This stops an accidental `format!`. A `String` is still a part, and
/// such a name means no library: the loader reads it in the module's scope (`session::tree::Tree::find_all`), and a declaration spelled like the first name of a line that means a
/// that names every field would not.
/// The message in antt's syntax ([`antt_syntax::message`]), for a reader that wants one string of it; for
/// The message that is this refusal and no more. It comes with its matter, `matter::scope::Finding::ImportRefused`, whoever makes it.
/// The names at the top of a module's own scope, as its text shows them: its children, the names that the leaves of its header bring, and what it declares. At the head of a `use` path
/// The pieces given, in order, as [`Parts`](crate::message::Parts): what `format!` is for a string. A piece
/// thrice), and how many of those at a message with something added: so that its silence can be told from its not having looked.
/// Two messages are equal if they say the same. The host's handle says nothing: antt "never compares, orders or hashes one" ([`Handle`]), so a refusal is the same
/// What a message holds beside what was found. (It has no equality of its own: [`Message`]'s leaves the handle out.)
/// What a tactic that looked for a call in vain says where the goal, as printed, shows a call that the term does not hold.
/// What an error says: what was found and, apart from it, what to write instead;
/// what it chooses so must not hang on how a stuck eliminator is displayed. A part that stays a part until its message is spelled ([`antt_syntax::parts`]) shows the call.
/// What stands between one piece of advice and the next ([`Message::advise`]).
/// What stopped the check of a module ([`WhyNot::Stopped`]).
/// What the child `child` of the module `parent` wants, to be one that everybody can name. `children_given`: as [`WhyNot::Private`]'s.
/// what was found alone, [`Message::finding`]. A front end with a syntax of its own spells the parts
/// Where a chain of stopped imports began ([`WhyNot::Stopped`]): the module, and the error that stopped it. That is an error of its own, or a cause of its own beside a stopped import
/// Whether [`Message::audit`] looks: only with debug assertions, as for antt's other audits (`evacuate.rs`). It is a check of
/// Whether `words`, which a resolver or a plug-in hands over as a string, finish a sentence that a module's name begins: "is …", "has …" and "not found …" do. Of antt's own reasons
/// Why a module cannot be had by whoever names it, or does not give what a line asks of it. The loader finds most of these out ([`crate::session::Modules::resolve`], the tree
/// write, since many test processes write to one file.
const _: () = assert!(size_of::<Message>() <= 4 * size_of::<usize>());
const _: () = assert!(size_of::<Part>() <= 4 * size_of::<usize>());
crate::wire!(
crate::wire!(
crate::wire!(
crate::wire!(
crate::wire!(
crate::wire!(enum Notion { ImportLine { plural } });
crate::wire!(enum WhyNot {
crate::wire!(struct Bottom { module, error });
crate::wire!(struct Import { module, path, behind_package, path_is_text, names, renamed, module_as, name_as, public, unfoldable });
crate::wire!(struct ImportRefused { written, from, why, mounts });
crate::wire!(struct MayDo { hint, unfolds, on_unfolding, on_natives });
crate::wire!(struct Message { found, more });
crate::wire!(struct NotHad { module, why, said, mounts });
crate::wire!(struct OwnScope(names, mounts));
crate::wire!(struct Parts(parts));
crate::wire!(struct Place { at, line, column });
crate::wire!(struct Typed { matter, added, touched });
fn begin_with_a_verb(words: &str) -> bool {
impl Bottom {
impl crate::wire::Wire for More {
impl Door {
impl Eq for Message {}
impl From<&Part> for Parts {
impl From<&Parts> for Parts {
impl From<&str> for Message {
impl From<&str> for Parts {
impl From<antt_text::show::Term> for Part {
impl From<Import> for Part {
impl From<Import> for Parts {
impl From<ImportRefused> for Message {
impl From<ImportRefused> for Part {
impl From<ImportRefused> for Parts {
impl From<Message> for String {
impl From<NotHad> for Part {
impl From<NotHad> for Parts {
impl From<Notion> for Part {
impl From<Notion> for Parts {
impl From<Part> for Message {
impl From<Part> for Parts {
impl From<Parts> for Message {
impl From<Place> for Part {
impl From<Place> for Parts {
impl From<String> for Message {
impl From<String> for Part {
impl From<String> for Parts {
impl Import {
impl ImportRefused {
impl Message {
impl NotHad {
impl Notion {
impl OwnScope {
impl Part {
impl Part {
impl PartialEq for Message {
impl Parts {
impl Place {
impl Print {
impl RunLimit {
impl std::fmt::Debug for Typed {
impl std::fmt::Display for Message {
impl std::ops::Deref for Print {
impl StoppedBy {
impl WhyNot {
impl WhyNot {
macro_rules! m {
pub const A_CALL_THAT_WAS_READ: &str = ". (A clause has fired here, so the recursive call that it left is really the function's eliminator. It is printed as the call, but this tactic does not see a call there. Give the lemma its arguments)";
pub const A_CALL_THAT_WAS_READ_NO_ADVICE: &str = ". (A clause has fired here, so the recursive call that it left is really the function's eliminator. It is printed as the call, but this tactic does not see a call there)";
pub enum Door {
pub enum Notion {
pub enum Part {
pub enum PathCame {
pub enum RunLimit {
pub enum SaidOfAModule {
pub enum Since {
pub enum StoppedBy {
pub enum WhyNot {
pub fn words(text: impl Into<std::borrow::Cow<'static, str>>) -> Part {
pub mod antt_syntax {
pub struct Bottom {
pub struct Import {
pub struct ImportRefused {
pub struct MayDo {
pub struct Message {
pub struct NotHad {
pub struct OwnScope(Vec<String>, antt_text::show::Mounts);
pub struct Parts(Vec<Part>);
pub struct Place {
pub struct Print(String);
pub(crate) const AUDITED: bool = cfg!(debug_assertions);
pub(crate) fn note_an_audit(line: std::fmt::Arguments<'_>) {
pub(crate) fn then() -> Part {
pub(crate) fn wants_pub(parent: &str, child: &str, children_given: bool) -> String {
pub(crate) static LOOKS: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
pub(crate) static LOOKS_WITH_AN_ADDITION: std::sync::atomic::AtomicUsize =
struct More {
struct Typed {
use crate::span::{Handle, LineMap, Span};
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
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
