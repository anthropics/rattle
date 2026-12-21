






























                                && atoms::atoms(&i.spelling).any(|p| p == text)
                            && atoms::atoms(operator.spelled()).any(|part| last.contains(part))
                            atoms::has_a_hole(&i.spelling)
                            return None;
                        .chain(besides.options.iter().map(|it| it.word))
                        .collect()
                        .filter(|i| {
                        .map(move |i| (i.spelling.clone(), q))
                        _ => None,
                        crate::tactic::Place::Word(word) => Some(*word),
                        dimension: Self::as_it_is_kept(dim),
                        if let Unbound::NamePartOfAnOperatorNotBrought { operator, .. } = &what.why
                        let finding = crate::matter::scope::Finding::NotInScope { what };
                        let what = Box::new(this.unbound(it));
                        name_part,
                        next: Self::as_it_is_kept(if dim == "j" { "k" } else { "j" }),
                        of_module: Self::as_it_is_kept(&path()),
                        owner,
                        part: *part,
                        return Unbound::NothingMoreIsKnown;
                        Some(ScopeError::of(at, finding))
                        {
                        || self.given_children.iter().any(is_a_childs);
                        || written.map_or_else(|| self.on_a_line(&line.path), str::to_string);
                        }
                        })
                    && !operators.iter().any(|op| ops.name(*op).ends_with(word))
                    && !part.chars().any(char::is_alphanumeric)
                    && !self.is_refused_here(it)
                    && !self.taken_from.has(&Unmarked::of(m.as_str()))
                    && (from == 0 || !left.is_empty())
                    && (part != "-" || !(declared(left) && declared(rest[0])))
                    && bound(left))
                    && has_it(e)
                    && it.starts_with(|c: char| c.is_ascii())
                    && ops.is_part(part)
                    && self.is_named_so_elsewhere(text)
                    && self.lookup_frames(word).is_none()
                    && self.lookup_local(it).is_none()
                    && self.lookup_local(word).is_none()
                    (self.asked.all_of(e).some_names().not_on_a_shelf().iter())
                    (self.passes_alike(e, export, name)).then(|| format!("{q}.{}", export.spelling))
                    .filter(new)
                    .filter_map(|(at, it)| {
                    .flatten()
                    .is_some_and(|it| self.frames.spelling_of(it.global).is_some())
                    .is_some_and(|row| !self.pattern_mode || self.is_a_constructor(row.global)),
                    // (a dash between two declared names is how a lemma is named, `length-map`)
                    // (of `(a.b t)` the path alone)
                    a_child.then(|| Unbound::AChildModuleIsSoNamed {
                    add: self.line_bringing(q, op),
                    alias: Self::name_spelling(alias),
                    from: Self::as_it_is_kept(&crate::names::written(&self.mounts.written(q))),
                    if dim.contains(['⟨', '⟩']) {
                    let a_child = self.declared_children().any(|c| is_a_childs(&c))
                    let dim = dim.strip_suffix('⟩').unwrap_or(dim);
                    let export = (self.asked.all_of(e).names().iter()).find(|i| i.global == *g)?;
                    let is_a_childs = |c: &Unmarked<'_>| takes_the_name(text, c);
                    let mut words = line.path.trim_start_matches('(').split([' ', '{']);
                    let name = owner;
                    let path =
                    let places = shapes.iter().flat_map(|it| it.places);
                    let why = Unbound::RefusedByTheHost { reason: *reason };
                    let words = places.filter_map(|it| match it {
                    let written = words.find(|word| line.path_is_text && !word.is_empty());
                    module: Self::as_it_is_kept(&crate::names::written(&self.mounts.written(q))),
                    name_part: name_part(text),
                    None => self.group_as_written(q),
                    operator: Self::name_spelling(op),
                    return NotInScope { name, ..of(why) };
                    return of(Unbound::InItsOwn {
                    return Some(Guess::NamedSoElsewhere);
                    Self::as_it_is_kept(&words.join(" "))
                    Some((group, true)) => crate::names::without_parentheses(&group).to_string(),
                    Some(_) => String::new(),
                    Unbound::TheCoreTextsAbstraction {
                    words
                    words.retain(|word| !word.is_empty());
                    || word.split_once(':').is_some_and(a_type))
                    }
                    }
                    })
                    }),
                    });
                    });
                !(left_out.contains(*it) || bound.contains(it) || this.means_something(it))
                !self.pattern_mode || matches!(self.globals.get(g).kind, GlobalKind::Con { .. })
                "{}.{text}",
                && !atoms::has_a_hole(&it.name)
                && !crate::names::like_a_variable(&it.name)
                && !probes.last().is_some_and(|probe| probe.covers(it.at))
                && (self.asked.named(table, name).first())
                && (self.lookup_pending(name).is_some() || self.lookup_frames(name).is_some())
                && alias != text
                && DERIVED_BEGIN.iter().any(|it| lower.starts_with(it)),
                && it.at.text(self.src) == it.name
                && it.binder.is_none()
                && self.text(TokIx(k + 1)) == "*"
                (crate::habits::way(it).or(crate::habits::way_of_a_name(it))).is_some()
                (part != text
                (path.map(|it| it.1).or(nearest.map(|it| it.2))).or_else(|| self.a_hidden_one(text))
                (rest.replace('·', "-"), child, false)
                (rest.to_string(), row.table.module.clone(), true)
                (self.asked.named(e, text).iter()).find_map(|i| self.frames.spelling_of(i.global))
                (self.below(table, name)).filter(|it| goes_before(nearest, name, it.confirmed));
                (self.frames.qualifiers().into_iter()).find_map(|(q, e)| {
                (self.taken_from.in_words()).filter_map(|(q, e)| Some((q, self.below(e, text)?)));
                (word.ends_with(':') && !word.ends_with("::")
                .collect(),
                .collect();
                .filter(|(name, _)| another(name));
                .filter(|(op, _)| self.frames.means(op).is_none())
                .filter(|(q, _)| *q != prim)
                .filter(|(q, _)| *q != prim)
                .filter(|child| self.a_child_to_be_named(&table.module, child).is_some());
                .filter_map(move |f| Some((f, self.bound_by_telescope(f.ty, bound)?)))
                .find(|it| names().any(|offered| offered == it));
                .flat_map(|(it, names)| names.into_iter().map(move |name| (name, Some(it))))
                .flat_map(|(q, e)| {
                .flat_map(|all| all.spellings().filter_map(|it| all.members(it).next()));
                .flat_map(|all| all.spellings().flat_map(|it| all.members(it)));
                .into_iter()
                .map(named)
                .map(|(ascii, sign)| name.replace(ascii, sign))
                .map(|it| (it, self.asked.all_of(it.1).some_names().spellings()))
                .split(' ')
                .take_while(|it| *it != ":" && !it.starts_with("--")))
                .then(|| [&[left, part], &rest[..]].concat())
                _ => Unbound::NothingMoreIsKnown,
                _ => Vec::new(),
                add: crate::message::Import::of(m, text),
                add: self.line_bringing(q, text),
                all,
                also: imported[1..].iter().map(|(q, _)| module(q)).collect(),
                also: None,
                also: None,
                bound,
                bound,
                bound,
                bound: Self::name_spelling(it),
                false => (self.asked.named(e, name).first())
                false => from_a_goal(f, &how),
                function,
                function,
                function: owner,
                function: self.named_at(f.name),
                GlobalKind::Tactic(shapes, besides) => {
                group: Self::as_it_is_kept(&match self.applied_as_written(q, text) {
                guess: None,
                guess: None,
                Hidden::ByTheHost(reason) => {
                Hidden::Fields => return of(Unbound::InItsOwnFields { record: owner }),
                Hidden::Own(part) => {
                Hidden::OwnWhere => home::WhoseWhere::ItsOwn,
                Hidden::SiblingsWhere => home::WhoseWhere::OfAFunctionOfItsMutualBlock,
                home::Finding::NotInScope { what },
                home::NotMeantEither::BroughtWithoutItsModule { name: stated() }
                if !near.is_some_and(|it| self.is_the_files_own(it.1))
                imported.iter().find(|it| has(it.1, g))?.0
                in_a_pattern: self.pattern_mode,
                last,
                left_out,
                let (left, part) = (&text[from..cuts[i]], &text[cuts[i]..cuts[j]]);
                let a_type = |(_, ty): (&str, &str)| ty.starts_with(char::is_alphabetic);
                let begins = self.path_begins(Dotted::plain(&dashed));
                let child = self.a_child_to_be_named(&table.module, first)?;
                let found = matches!(begins, Begins::Modules(e, name) if has_it(&e, name));
                let name = format!("{q}.{}", self.however_joined(module, rest)?);
                let name = Self::name_spelling(&meant);
                let near = nearest.as_ref().map(|it| (it.0, it.1));
                let nearest = self.the_nearest_name(text);
                let path = (self.in_a_module(text)).filter(|it| goes_before(near, text, it.0));
                let rest = self.however_joined(&row.table, rest)?;
                let rest = words[j].as_ref()?;
                local.site,
                m.starts_with(crate::session::NATIVE_MODULE_PREFIX)
                matches!(self.lookup_frames(it), Some(Visible::Global(g)) if g == sort)
                meant: Self::as_it_is_kept(&meant),
                module: module(q),
                module: Self::as_it_is_kept(m),
                name: Self::name_spelling(sign),
                name: Self::name_spelling(text),
                name: stated(),
                name_part,
                nearer: crate::message::Place::new(self.src, self.lines(), nearest.site),
                None => {
                None => {}
                None if text == "‹out" => Unbound::MarkOfWhatIsOutOfReach,
                None if text == "‹private" => Unbound::MarkOfAPrivateItem,
                option_of: None,
                option_of: None,
                options: (options.iter().map(|o| Self::word_of_a_tactic(o.word))).collect(),
                part: Self::as_it_is_kept(part),
                part: Self::as_it_is_kept(words[1]),
                remedy: self.how_to_bind_it(f, &how, text, text),
                return behind(alias, module);
                return behind(first, module);
                return found.then_some(None);
                return None;
                return None;
                return None;
                return of(Unbound::BroughtUnderAnotherName {
                return of(Unbound::NamePartOfAnOperatorNotBrought {
                return said;
                return Some(home::Hint::DidYouMean { name });
                return Some(home::NotMeantEither::AModule { name: stated() });
                said.why = Unbound::NothingMoreIsKnown;
                said.why = why;
                self.no_module_has.borrow_mut().insert(dashed.clone());
                several: words.len() > 3,
                Some((name, None, true))
                Some(_) => return (!self.pattern_mode).then_some(None),
                Some(dim) if !dim.trim_end_matches('⟩').is_empty() => {
                Some(line) => Some(Unbound::DeclaredFurtherDown { line: line as u64 }),
                Some(Visible::Cons(_)) => return Some(None),
                Some(Visible::Global(g)) => return fits(g).then_some(None),
                tactic: Self::name_spelling(tactic),
                told.into_iter()
                true => !self.pattern_mode,
                true => passed_over(),
                whose,
                why: Unbound::NothingMoreIsKnown,
                why: Unbound::UnderscoresForHoles { meant },
                write: qualified.iter().map(|q| Self::name_spelling(q)).collect(),
                write: {
                written,
                written,
                written: as_it_stands(),
                written: Self::as_it_is_kept(spelled),
                {
                |q: &str| Self::as_it_is_kept(&crate::names::written(&self.mounts.written(q)));
                || !operators.is_empty()
                || before.is_some_and(|word| !wants_more(word))
                || crate::token::Numeral::is(name)
                || ops.starting_with(false, words[1]).next().is_some()
                || self.declared_children().any(|c| c == module))
                || self.lookup_frames(name).is_some()
                || self.lookup_local(name).is_some()
                || self.lookup_pending(name).is_some()
                || word == "in"
                }
                }
                }
                }
                }
                }
                })
                })
                }),
                });
                });
                },
            !words[0].is_empty()
            "ap_", "ap-", "tail_", "tail-", "noconf", "no_conf", "no-conf", "diag", "below", "rec",
            "is_", "isset",
            && !matches!(said.guess, Some(Guess::DidYouMean { add: None, .. }))
            && !part.contains(char::is_alphanumeric)
            && !self.cst.has_a_field(is)
            && !self.is_the_files_own(text)
            && !self.taken_from.has(&Unmarked::of(axiom))
            && (self.frames.qualifier(module.characters()).is_some()
            && *place == at
            && *place == at
            && *word == text
            && before.ends_with(['(', '{', '⦃'])
            && let Some(line) = self.declared_below(text, at)
            && let Some(names) = from.split(['(', ')', '{', '}', '"', '\n']).next()
            && let Some(tight) = (names
            && matches!(said.why, Unbound::NothingMoreIsKnown)
            && self.mod_lines.is_some()
            && self.ops_at(start).is_part(&part)
            (!names.is_empty()).then_some(home::Hint::BeginAlike { names })
            (e.as_ref()).is_ok_and(|e| self.asked.has_a_row(e, text))
            (false, _) => home::NotMeantEither::AnotherOfTheFile { name: stated() },
            (false, _) => HowToBind::UseWhatTheLeftWrites,
            (false, _) if self.lookup_blocks(name).is_none() => {
            (near.edits <= most).then_some(home::Hint::DidYouMean { name })
            (self.asked.named(e, text).iter()).any(|it| it.global == g && e.passes(it).is_empty())
            (self.signatures.iter().rev())
            (self.src.get(..at.start as usize)).and_then(|it| it.split_whitespace().last());
            (taken.is_none()).then_some((below.name, Some(line), below.confirmed))
            (true, false) => home::NotMeantEither::Brought {
            (true, false) => HowToBind::OnTheLeft {
            (true, true) => home::NotMeantEither::BroughtWithItsModuleSoNamed { name: stated() },
            (true, true) => HowToBind::AtItsPlaceAmongTheArguments {
            )
            ))
            ))
            .chain([text.len()])
            .chain(self.frames.all_spellings())
            .chain(self.pending.iter().map(|p| p.name.as_str()))
            .collect();
            .collect();
            .collect();
            .collect();
            .filter(|(_, e)| !covered(e))
            .filter(|(m, e)| {
            .filter(|(q, e)| *q != prim && self.asked.has_a_row(e, text))
            .filter(|meant| atoms::atoms(meant).any(|it| it == part))
            .filter(|name| !name.contains(char::is_alphanumeric));
            .filter(|name| another(name))
            .filter_map(crate::names::with_holes)
            .filter_map(|g| {
            .filter_map(|it| it.name.rsplit_once('.'));
            .find(|(o, _)| o.as_str() == head || !refused && atoms::atoms(o).any(|p| p == text))
            .find(|word| {
            .find_map(|f| Some((f, self.bound_by_telescope(f.ty, text)?)))
            .find_map(|joint| self.as_one_name(before, format!("{before}{joint}{last}")))
            .iter()
            .map(|(m, _)| m.as_str())
            .map(|(q, e)| (q, &**e))
            .map(|name| (name, None));
            .mentioned
            .min()
            // (A note asks this of text that is admitted too, at each projection from an item. So what no module has is asked once.)
            // (a row that has not been looked up is no constructor's)
            _ => &[],
            _ => false,
            _ => None,
            _ => None,
            _ => text,
            _ if crate::token::begins_like_a_list(text) => "[x]",
            _ if quoted => "b\"a\"",
            all,
            also: None,
            bound: names.bound.iter().map(|it| it.at).collect(),
            bound: Self::name_spelling(bound),
            bound: Self::name_spelling(bound),
            confirmed,
            constructors: (self.globals.looks().cons_of(sort).into_iter())
            crate::nearest::nearest(text, here.chain(elsewhere))
            cst::Decl::Open(o) => o.using.items.iter().any(|it| is(it.local())),
            cst::Decl::Sig { name, .. } => is(*name),
            cst::Expr::Seq(items) => &items[..],
            false => home::WhichHasTheHole::ThisName,
            false => self.unbound(text),
            Free {
            function: self.named_at(f.name),
            function: self.named_at(f.name),
            group,
            guess: None,
            home.is_none_or(|it| files.any(|file| file == it.of.2))
            if before.contains('.') {
            if found.is_none() && !self.pattern_mode {
            if let [(op, q)] = ops.as_slice() {
            if let Some((alias, module)) = self.frames.qualifier_of(&below.module) {
            if let Some(alias) =
            if let Some(meant) = with_a_sign.or(meant) {
            if let Some(module) = self.frames.qualifier(as_a_module.characters()) {
            if let Some(why) = instead {
            if said.guess.is_some() && !arith {
            if self.no_module_has.borrow().contains(&dashed) {
            it.kind == MentionKind::Name
            Item::HoleFilled { open, close, .. } => Some(self.span(*open).join(self.span(*close))),
            last: dotted.map(|it| it.1.to_string()).collect(),
            left_out,
            let (near, meant, ()) = crate::nearest::nearest(name, modules.map(|it| (it, ())))?;
            let (owner, name_part) = (Self::name_spelling(f), (f != head).then(|| name_part(text)));
            let (q, below) = found.next().filter(|_| found.next().is_none())?;
            let (slot, nearest) = self.lookup_local(it)?;
            let add = crate::message::Import::of(axiom, text);
            let alike = crate::nearest::beginning_alike(name, names());
            let all = (brought.map(|it| it.global)).chain(tables.map(|it| it.global));
            let as_a_module = Unmarked::of(first);
            let behind = |q: &str, module| {
            let binder = self.named_at(*binder);
            let bound = bound.iter().filter(|at| group.covers(**at));
            let bound = TextSet::from_iter(bound.map(|at| at.text(this.src)));
            let brought = (self.frames.lines().map(|it| &it.imports))
            let brought = (this.frames.lines().map(|it| &it.imports))
            let children = (lines.flat_map(|lines| lines.children(&table.module)))
            let cut = |(i, j): (usize, usize)| {
            let elsewhere = (self.named_on_lines())
            let ends = || (k..cuts.len()).flat_map(|i| (i + 1..cuts.len()).map(move |j| (i, j)));
            let fits = |g| {
            let foreign = |it: &str| {
            let found = (self.taken_from.in_words()).find(|(_, e)| has_it(e, &dashed));
            let GlobalKind::Con { sort } = row.kind else {
            let has_it = |e: &ModuleExports, name| match e.waits_for(name) {
            let here = all[from..].iter().take_while(|at| at.end <= group.end);
            let here = here.map(|at| (*at, at.text(this.src)));
            let home = self.asked.all_of(table).some_names().late_row(name);
            let instead = match self.declared_below(text, at) {
            let line = crate::message::Import::module(&below.module);
            let line = line.by_the_path(&format!("{q}.{first}"));
            let lines = self.mod_lines_for_the_leaves.iter();
            let means = self.lookup_local(self.text(*binder));
            let meant = (path.map(|it| it.name)).or(nearest.map(|it| it.1.to_string()));
            let meant = Self::as_it_is_kept(&self.named_with_underscores(sign)?);
            let missing = here.filter(|(_, it)| {
            let missing = Vec::from_iter(missing);
            let module =
            let modules = children.chain(rows.map(|row| row.spelling.characters()));
            let mut files = brought.map(|it| self.globals.file_of(it.global));
            let mut found =
            let mut ops: Vec<(String, &str)> = (self.named_on_lines())
            let name = Self::name_spelling(meant);
            let name = stated();
            let names = self.asked.all_of(table).some_names().spellings();
            let names = || names.iter().copied();
            let names: Vec<_> = alike.into_iter().map(Self::name_spelling).collect();
            let names_it = |it: &&str| {
            let nearest = crate::nearest::nearest(name, names().map(|n| (n, ())));
            let nearest = nearest.map(|it| (it.0, it.1));
            let new = |(_, it): &(_, &str)| left_out.insert(it.to_string());
            let operators = ops.with_part(word);
            let own = antt_text::names::bare(row.name);
            let path =
            let row = self.globals.get(*g);
            let rows = self.asked.all_of(table).modules().into_iter();
            let shared = e.block_path().and_then(|it| self.shared(it));
            let sign = (local.name.as_deref()).filter(|n| !n.contains(char::is_alphanumeric))?;
            let tables = tables.flat_map(|it| this.asked.all_of(it.1).names());
            let tables = this.frames.qualifiers().into_iter();
            let tactics = all.map(|it| this.globals.get(it).kind);
            let taken = self.row_spelled_for(RowFor::ModuleBrought(&as_a_module), None);
            let told = (!{ words }.any(foreign)).then_some(missing);
            let ty = it.strip_prefix(text).and_then(|it| it.strip_prefix(':'));
            let ty = self.frames.all_spellings().find(names_it)?;
            let what = Box::new(NotInScope {
            let whole = Some(vec![&text[from..]]).filter(|it| bound(it[0]));
            let whose = match why {
            let with_a_sign = [("<=", "≤"), (">=", "≥"), ("==", "≡"), ("!=", "≢")]
            let words = missing.iter().map(|it| it.1).chain([e.span.text(this.src)]);
            let write = Self::as_it_is_kept(&part);
            let written = nearest.site.holds_in(self.src) && nearest.site != Span::default();
            let written = Self::as_it_is_kept(binder);
            let written = Self::as_it_is_kept(spelled);
            let written = Self::as_it_is_kept(tight);
            like_a_derived_name: !self.pattern_mode
            match self.has_the_label(f, bound) || !means_something_else {
            match self.lookup_frames(&dashed) {
            module,
            name.is_empty()
            name: format!("{first}.{rest}"),
            name: Self::name_spelling(text),
            None => asked.into(),
            None => match text.strip_prefix('⟨') {
            None => None,
            None => of(a_block.unwrap_or(Unbound::NothingMoreIsKnown)),
            None => return None,
            None => {
            None if elsewhere => Unbound::WrittenSoElsewhere {
            None if self.frames.qualifier(name).is_some() => {
            ops.dedup();
            ops.sort_unstable();
            option_of: None,
            remedy: self.how_to_bind_it(f, how, bound, text),
            return (!means_something_else).then(|| from_a_goal(f, &how));
            return names.into_iter().find(|it| *it == name);
            return None;
            return None;
            return None;
            return of(a_block.unwrap_or(Unbound::AModule));
            return of(Unbound::AModuleHasIt {
            return of(Unbound::ANativeModuleHasIt {
            return of(Unbound::BoundByTheSignature {
            return of(Unbound::GluedPunctuation {
            return of(Unbound::InAWhereBlock {
            return of(Unbound::TheAxiomModuleHasIt { add });
            return of(Unbound::UnderscoresForHoles {
            return said;
            return Some(home::NotMeantEither::AConstructor { name, write });
            return Unbound::ALabelBeforeAs { binder };
            return Unbound::AModule;
            return Unbound::ColonSetTight { written };
            return Unbound::DeclaredFurtherDown { line: line as u64 };
            return Unbound::NothingMoreIsKnown;
            return Unbound::SetApartFromItsOperator { write };
            return Unbound::WrittenSoElsewhere { written };
            return;
            return;
            said.guess = (self.as_a_goal_shows_it(text, start)).or_else(|| {
            said.guess = None;
            said.option_of = Some(Self::name_spelling(tactic));
            said.why = self.what_else_is_known(text, start, at);
            said.why = Unbound::ColonSetTight { written };
            said.why = Unbound::DeclaredFurtherDown { line: line as u64 };
            said.why = Unbound::NoOptionOfThisTactic {
            self.locals.lookup_among(it, slot)?;
            self.lookup_local(name).is_none()
            self.named_at(f.name),
            self.text(*label) == text && means.is_some_and(|(_, l)| l.site == self.span(*binder))
            self.toks.kind(TokIx(k)) == TokKind::Rw(crate::token::Rw::Use)
            self.whole.first_of_a_decl(*first),
            self.whole.last_of_a_decl(*last),
            Self::name_spelling(bound).of_an_instance(how.kind == BinderKind::Instance),
            Self::name_spelling(written),
            shared.is_some_and(|item| self.has_member(item, text))
            Some((_, it)) if (self.asked).for_what_only_a_refusal_tells(|| is_brought(it)) => {
            Some((q, _)) => Some(self.line_bringing(q, name)),
            Some(format!(
            Some(in_it) => of(Unbound::ABlockHasIt { in_it }),
            Some(line) => crate::m![asked, " If so, add `", line, "`"],
            Some(mut words) => Unbound::ReadAsOneName {
            Some(row) => {
            Some(ScopeError::of(
            Some(Self::name_spelling(&format!("{ty}.{own}")))
            Some(Some(self.line_bringing(found?.0, &dashed)))
            Some(Visible::Cons(gs) | Visible::Ambiguous(gs)) => gs,
            Some(Visible::Global(g)) => vec![g],
            Some(Visible::Where(_) | Visible::Opened(_)) => Vec::new(),
            text == "b" && (self.src.get(at.end as usize..)).is_some_and(|t| t.starts_with('"'));
            true => home::WhichHasTheHole::ThatName,
            true => NotInScope {
            ty.is_some_and(|ty| ty.is_empty() || ty.starts_with(char::is_alphabetic))
            Unbound::AModuleHasIt { add, .. }
            Vec::from_iter(
            Vec::from_iter(tactics.flat_map(|kind| match kind {
            while probes.pop_if(|probe| probe.end <= it.at.start).is_some() {}
            why,
            word.ends_with(['(', '[', '{', '=', ',', ';', '.', '|', ':', '↦', '→', '←'])
            words[k] = whole.or_else(|| ends().filter_map(cut).min_by_key(Vec::len));
            written.then(|| Guess::Hidden {
            written: Self::name_spelling(text),
            {
            | Unbound::ANativeModuleHasIt { add, .. }
            | Unbound::NamePartOfAnOperatorNotBrought { add, .. } => Some(add),
            | Unbound::TheAxiomModuleHasIt { add }
            |(f, how): &(&InHand, BoundSo)| how.kind.is_implicit() && !self.has_the_label(f, bound);
            |it: &&term_names::Bound| it.kind != BoundKind::Variable || atoms::has_a_hole(&it.name);
            || atoms::has_a_hole(bound);
            || crate::tactic::is_the_preludes(bound)
            || self.cst.decls.iter().any(declares)
            || self.level_index(bound).is_some()
            || self.lookup_frames(bound).is_some()
            || self.lookup_pending(bound).is_some()
            || self.ops_at(start).is_part(bound)
            }
            }
            }
            }
            }
            }
            }
            }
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
            })
            }))
            });
            });
            });
            });
            });
            });
            });
            });
            });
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
        &self,
        &self,
        &self,
        (['-', '_'].iter())
        (how.kind.is_implicit()).then(|| {
        (near.edits == 0).then_some(name)
        (self.asked).for_what_only_a_refusal_tells(|| {
        (self.asked).for_what_only_a_refusal_tells(|| {
        (self.frames.all_spellings().chain(locals))
        (self.module_name.as_ref() != Some(&module)).then(|| Below {
        ) = (&mut free, self.span(first).join(self.span(last)));
        );
        );
        // (`-3` may be `- 3`, which is looked at first)
        // (`-x` is offered as `- x` only if `-` is a prefix operator or the word before can end an operand)
        // (`arith` keeps its hint beside the near name: a project may have a set of rules of its own)
        // (a constructor that is declared under a brought name has to give way, so the advice to rename stays)
        // (a lemma is often named by several operators, `n+0≡n`: a near name comes first)
        // (a name part, and what is no name, are stated as the text has them)
        // (a near name that is in scope may be what was meant)
        // (a row for an item of a file from which no line brought any need not be looked up)
        // (also in another clause's `where` block, off whose names the display keeps too)
        // (an outer function's argument gives way to the inner one's)
        // (behind a named block's name a member of a type of that name comes first, on a `use` line too)
        // (No line can bring a name that the file declares, or that a child module of it has, so the advice to add one gives way, and the line goes with it. It is met under a glob: the
        // (not in a term that a front end hands over, whose modules its author does not see)
        // (Rust's byte string is read as the name `b` and a quoted text)
        // (then it may as well be a variable that another hides, or the signature's earlier one)
        // (working back from the end: how the name from each cut on splits into names and operator parts in turn, at the fewest parts; an empty name only at either end)
        // module has the name, and the declaration further down covers the glob's row.)
        ];
        const DERIVED_BEGIN: [&str; 12] = [
        crate::habits::way_of_a_name(text).is_some()
        else {
        f.labels.iter().any(|label| self.text(*label) == name)
        for (k, &from) in cuts.iter().enumerate().rev() {
        Free {
        home::OwnerOfMembers::DataType {
        if !atoms::has_a_hole(text) {
        if !imported && !to_unfold && !clashes && !write.is_empty() {
        if !quoted
        if (first.0..last.0).any(a_star) {
        if cuts.len() > 40 {
        if is_there {
        if let Some((_, binder)) = self.labels_before_as.iter().rev().find(in_force) {
        if let Some((before, from)) = self.src.split_at_checked(at.start as usize)
        if let Some((f, how)) = (self.signatures.iter().rev())
        if let Some((f, how)) = binding(bound).skip(1).find(left_out) {
        if let Some((f, why)) = (self.hidden.iter().rev())
        if let Some((place, tactic, options)) = &self.anothers_option
        if let Some((place, tactic, word)) = &self.a_word_with_no_numeral
        if let Some((q, e)) = imported.first() {
        if let Some(binder) = locals.find(tight) {
        if let Some(line) = line_to_add {
        if let Some(line) = self.declared_below(text, at) {
        if let Some(m) = native.first() {
        if let Some(meant) = crate::names::with_holes(text).or_else(declared) {
        if let Some(part) = before.map(|before| format!("{before}{text}"))
        if let Some(part) = crate::token::glued_punctuation(text) {
        if let Unbound::ABlockHasIt { .. } = said.why
        if matches!(said.why, Unbound::NothingMoreIsKnown) {
        if quoted || elsewhere && !signed {
        if self.available.get(axiom).is_some_and(has_it)
        if self.frames.means(text).is_none() && self.frames.means_past(text, true).is_some() {
        if self.is_the_files_own(first) {
        if several || arith || matches!(said.why, Unbound::NothingMoreIsKnown) {
        if text.contains('.') {
        if variables > 1 || how.again {
        imported.sort_unstable_by_key(|(q, _)| *q);
        left_out.insert(e.span.text(self.src).to_string());
        let (
        let (before, last) = text.rsplit_once('.')?;
        let (bound, (f, how)) = (plain.iter()).find_map(|it| Some((it, binding(it).next()?)))?;
        let (first, last) = (
        let (first, rest) = at_its_first_joint(name)?;
        let (first, rest) = at_its_first_joint(text)?;
        let (function, bound, written) = (
        let (name, add, confirmed) = (self.asked).for_what_only_a_refusal_tells(|| {
        let (name, marks) = (Self::name_spelling(&name), None);
        let (near, name, ()) = crate::nearest::nearest(name, names)?;
        let (near, name, module) = (self.asked).for_what_only_a_refusal_tells(|| {
        let (rest, module, confirmed) = match self.asked.module_named(table, &Unmarked::of(first)) {
        let (Some(name), Some(first), Some(last), true) = (name, group.first(), group.last(), told)
        let (spelled, name) = (name, Self::name_spelling(name));
        let a_block = self.it_is_a_block(text, brought);
        let a_star = |k| {
        let add = match module {
        let all = Vec::from_iter(free.map(|it| it.at));
        let another = |name: &str| !plain.iter().any(|base| base == name) && !refused(name);
        let arith = text == "arith" && matches!(said.why, Unbound::WrittenSoElsewhere { .. });
        let as_it_stands = || Self::as_it_is_kept(text);
        let asked = format!("did you mean `{}`?", crate::names::shown(&dashed));
        let axiom = crate::session::AXIOM_MODULE_NAME;
        let before =
        let behind_its_type = |g: &GlobalId| {
        let binding = |bound| {
        let bound = |name: &str| {
        let brought = |g| {
        let clashes = self.hidden.why(name) == Some(Hidden::Own(home::OwnPart::Type));
        let covered = |e: &ModuleExports| {
        let cuts: Vec<usize> = (text.char_indices().map(|(i, _)| i))
        let declared = |name: &str| {
        let declared = || self.named_with_underscores(text);
        let declares = |d: &cst::Decl| match d {
        let dotted = names
        let elsewhere = crate::habits::way(spelled).is_some() && !self.is_the_files_own(text);
        let found = || joined.find(|it| it != path && self.asked.has_a_row(table, it));
        let free = names.mentioned.iter().filter(|it| {
        let from = all.partition_point(|at| at.start < group.start);
        let from_a_goal = |f: &InHand, how: &BoundSo| Guess::FromAGoal {
        let has = |e: &ModuleExports, g| {
        let has_it = |e: &Result<Arc<ModuleExports>, _>| {
        let head = text.split('.').next().unwrap_or(text);
        let here = (self.locals.iter().filter_map(|l| l.name.as_deref()))
        let imported = !qualified.is_empty();
        let in_force = |(label, binder): &&(TokIx, TokIx)| {
        let inside = |at: Span| within.start <= at.start && at.end <= within.end;
        let is = |it: TokIx| self.text(it) == bound || parts_of(self.text(it)).any(|p| p == bound);
        let is = |t| self.text(t) == text || parts_of(self.text(t)).any(|part| part == text);
        let is_brought = |table: &ModuleExports| {
        let is_there = self.asked.has_a_row(table, name);
        let items = self.whole.exprs().iter().flat_map(|it| match it {
        let its_own =
        let left_out =
        let left_out = how.kind.is_implicit() && (how.again || !self.has_the_label(f, bound));
        let left_out = left_out.map(str::to_string).collect();
        let left_out = own.chain(words).chain([crate::tactic::BACK_MARK]);
        let line = (self.asked).for_what_only_a_refusal_tells(|| {
        let line_to_add = match &said.why {
        let locals = (self.locals.iter().filter_map(|local| local.name.as_deref()))
        let lower = crate::names::before_it_gave_way(member).to_lowercase();
        let marks = (near == Near::SAME_CHARACTERS).then(|| match name.contains(atoms::HOLE) {
        let means_something_else = variables == 1
        let missed = e.message.matter().map(|it| it.code()) == Some("not-in-scope");
        let module = Unmarked::of(text);
        let more = self.leaving_no_mark(|this| {
        let mut bound = self.locals.iter().filter(|local| inside(local.site));
        let mut free = (self.free_names.take()).unwrap_or_else(|| self.names_that_may_be_missing());
        let mut imported: Vec<(&str, &ModuleExports)> = (self.named_on_lines())
        let mut joined = ["-", "_"].map(|joint| path.replace('.', joint)).into_iter();
        let mut locals = self.locals.iter().rev().filter_map(|it| it.name.as_deref());
        let mut native: Vec<&str> = (self.available.sorted())
        let mut probes = Vec::from_iter(items.filter_map(|it| match it {
        let mut qualified: Vec<String> = (others.iter())
        let mut said = self.unbound(text);
        let mut said = self.unbound_as_far_as_is_known(text, start, at);
        let mut words: Vec<Option<Vec<&str>>> = vec![None; cuts.len()];
        let name = self.span(name);
        let named = |g| Self::name_spelling(self.globals.get(g).name);
        let names = names.into_iter().map(|it| (it, ()));
        let names = read.map(|it| it.names).unwrap_or_default();
        let names = self.asked.all_of(table).some_names().spellings();
        let of = |why| NotInScope {
        let ops = self.ops_at(start);
        let others = match self.lookup_frames(name) {
        let own = (names.bound.iter().filter(its_own)).flat_map(|it| atoms::atoms(&it.name));
        let passed_over = || Guess::PassedOver {
        let plain = with_the_displays_suffix_off(text);
        let plain = with_the_displays_suffix_off(text);
        let prim = crate::session::PRIM_MODULE_NAME;
        let prim = crate::session::PRIM_MODULE_NAME;
        let quoted =
        let read = term_names::names_in_parsed((self.src, self.toks, self.whole), self.stack);
        let reads = |words: &Vec<&str>| {
        let refused = self.the_host_refuses(head);
        let refused = |name: &str| self.the_host_refuses(name) && self.lookup_local(name).is_none();
        let several = matches!(said.why, Unbound::ReadAsOneName { several: true, .. });
        let signed = (text.strip_prefix('-')).is_some_and(crate::token::Numeral::is);
        let so_named = |local: &&Local<'_>| local.name.as_deref() == Some(bound);
        let spelled = match text {
        let stated = || Self::name_spelling(name);
        let tight = |it: &&str| {
        let told = bound.find_map(|local| {
        let told = missed && !self.reads_on && self.names_may_be_lent.is_none();
        let variables = self.locals.iter().filter(so_named).count();
        let wants_more = |word: &str| {
        let words = self.leaving_no_mark(|this| {
        let write: Vec<_> = others.iter().filter_map(behind_its_type).collect();
        match (left_out, how.explicit_before) {
        match self.a_block_that_has(text, false) {
        match self.refusals_are_untold() {
        match words[0].take().filter(|it| it.len() > 1 && reads(it)) {
        member: &str,
        most: usize,
        name: &str,
        name: &str,
        native.sort_unstable();
        probes.sort_by_key(|it| std::cmp::Reverse(it.start));
        qualified.retain(|q| q.split('.').next() != Some(name));
        said
        said
        self.asked.for_what_only_a_refusal_tells(found)
        self.free_names = Some(free);
        self.missed.extend(more.into_iter().map(|it| (name, it)));
        Some((confirmed, Guess::DidYouMean { name, add, marks }))
        Some((near, spelled, Guess::DidYouMean { name, add, marks }))
        Some(match (imported, qualified.is_empty()) {
        Some(match line {
        sort: GlobalId,
        table: &ModuleExports,
        to_unfold: bool,
        told.unwrap_or(refusal)
        use term_names::{BoundKind, MentionKind};
        with_the_displays_suffix_off(text).iter().find_map(|it| {
        {
        {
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
        })
        })
        })
        })
        })
        })
        })
        }));
        });
        });
        });
        });
        });
        });
        })?;
        })?;
        })?;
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
        };
        };
    #[cold]
    #[cold]
    (plain && !first.is_empty() && !rest.is_empty()).then_some((first, rest))
    ) -> home::OwnerOfMembers {
    ) -> Option<home::Hint> {
    ) -> Option<home::NotMeantEither> {
    /// "did you mean `le_trans`?": a guess at what the name `text`, which is not in scope, was meant to be. The candidates are the names in scope here and, after them, the
    /// [`crate::nearest`] alone says what is near and how; the words go by that. Of a name that differs only in a hole for a `_`, that is said.
    /// [`Self::unbound_as_far_as_is_known`] of a name of which [`Self::unbound`] knows no more than that it is not in scope.
    /// [`Self::unbound_at`] without the guess.
    /// [`Self::unbound`], which goes through all that is in scope, if someone is told; else the bare refusal.
    /// `Foo-a` or `Foo_a` for the path `Foo.a` of a `use` line, if `table` has such a name.
    /// `Foo-a`, `Foo·a` or `Foo_a` as `Foo.a`, if `table` has a row for a module `Foo` that has `a`, or its module has a child `Foo` other than this file.
    /// `Foo-a`, `Foo·a` or `Foo_a`, which is not in scope, as `Foo.a`: if a module is in scope as `Foo` and has `a`, or if one module alone on a `use` line has a module `Foo` ([`Self::below`]).
    /// `Foo.a`
    /// `n'` under two variables `n`: a goal shows the outer one so.
    /// `refusal`, of the text at `within`. But if that binds a name with no letter or digit, as `x :: xs` binds `::`, and `_::_` is in scope: what a term is told of `::`.
    /// Advice for the dotted name `text`, if its last two names with a dash or a `_` between them are one name.
    /// Advice to write `dashed`, which begins with `before`, if it names something: behind the names before its last, or in scope, or in a module on a `use` line. In a pattern, only
    /// Call it in the scope of the block around. It notes nothing where a `use *` could bring names, or a missing word is of another language ([`crate::habits`]).
    /// If `e` refuses the declaration `name` for a name that is not in scope, notes a refusal for each other plain name in `group` that nothing binds ([`Admit::refused_too`]).
    /// if that is a constructor.
    /// It is a guess, so it is put as a question, and as advice that may not bear on what was found: what was found is the same with the guess and without. A
    /// line left out or renamed; that `Prim.Axiom` or a native extension's module has it; that it is a part of an operator of such a module; that a signature being read binds it; or that
    /// names only those count that have no letter or digit.
    /// names that the modules named on this file's `use` lines have and the lines do not bring: such a one comes with the line to add. Only the one that is strictly nearest is given, and
    /// Not if the text binds or declares `Foo` itself. With the guess, [`Below::confirmed`].
    /// punctuation is glued to it.
    /// qualified name gets none. What is looked through is marked as neither used nor read.
    /// scope in a clause that does not bind it, with a suffix where the plain spelling means something else. Otherwise the suffix tells another variable from the argument.
    /// The data type `sort`, as the refusal of its member `member` tells of it.
    /// the last names of its dotted names, which may begin operators
    /// The module below `table` that is nearest to `name`, which it lacks, and at most `most` edits away: a child that this file may name, or a module that the table passes on.
    /// the module's table has `a`. A child's table is not at hand, so it is not asked
    /// the module's whole name
    /// The name of `table` that is `name`, or is `name` but for how it is joined and cased.
    /// The name of `table` that is nearest to `name`, which it lacks, or the path into a module below it that is spelled as `name` is, but first the name with a sign for `<=`, `>=`, `==` or `!=`; or else those of its names that begin as `name` does.
    /// The operator of which `part` would be a part, if a name in scope looks like it with `_` for each hole: `◌::◌` of `::`, where `_::_` is in scope. Of the local
    /// the places of the names that the text binds
    /// The scope checker cannot know where a text came from, so this is said with an "if", as advice that may not bear on what was found, and only where nothing surer is known.
    /// What [`Self::not_in_scope_at`] says, as data: its doc lists what is looked at, and in which order.
    /// What [`Self::not_meant`] adds to the refusal of a use of `name`, as data. `to_unfold`: it is a name to unfold, so no constructor is offered.
    /// What is known of `text`, a name that nothing binds: that it is [`Self::hidden`] here (`text` may be dotted: its first segment is looked at); that a module on a `use` line has it, which the
    /// what the file declares or opens, the parts of the operators that it binds, tactics' words, and what has been told
    /// What the name `text`, which is not in scope, is if it was pasted from a goal: `two'` where the signature of a function being defined binds `two` as an implicit argument. A goal shows that argument, which is out of
    /// What to do about `bound`, a name that the signature of `f` binds as [`Self::bound_by_telescope`] says, so that the clause's text can write it as `written`.
    /// where the undotted, unescaped names stand that no binder takes; without names like a variable's, names with a `◌` and names in probes
    /// Whether [`crate::habits::NAMES`] has `text`, and the file binds or declares no such name, nor a field.
    all: Vec<Span>,
    bound: Vec<Span>,
    confirmed: bool,
    fn a_hidden_one(&self, text: &str) -> Option<Guess> {
    fn as_a_goal_shows_it(&self, text: &str, start: usize) -> Option<Guess> {
    fn as_one_name(&self, before: &str, dashed: String) -> Option<crate::message::Parts> {
    fn below(&self, table: &ModuleExports, name: &str) -> Option<Below> {
    fn has_the_label(&self, f: &InHand, name: &str) -> bool {
    fn how_to_bind_it(&self, f: &InHand, how: &BoundSo, bound: &str, written: &str) -> HowToBind {
    fn however_joined<'t>(&self, table: &'t ModuleExports, name: &str) -> Option<&'t str> {
    fn in_a_module(&self, text: &str) -> Option<(bool, Guess)> {
    fn is_named_so_elsewhere(&self, text: &str) -> bool {
    fn named_with_underscores(&self, part: &str) -> Option<String> {
    fn names_that_may_be_missing(&mut self) -> Free {
    fn the_nearest_name(&self, text: &str) -> Option<(Near, &str, Guess)> {
    fn unbound_as_far_as_is_known(&self, text: &str, start: usize, at: Span) -> NotInScope {
    fn what_else_is_known(&self, text: &str, start: usize, at: Span) -> Unbound {
    last: TextSet<String>,
    left_out: TextSet<String>,
    let (first, rest) = (name.split_once("::")).or_else(|| name.split_once(['-', '·', '_']))?;
    let first = at_its_first_joint(written).map(|it| it.0);
    let plain = !name.contains('.') && !atoms::has_a_hole(name);
    module: String,
    name: String,
    nearest.is_none_or(|(near, name)| near.edits > 0 && (confirmed || Some(name) == first))
    pub(super) fn a_data_type_that_lacks(
    pub(super) fn dashed_in(&self, table: &ModuleExports, path: &str) -> Option<String> {
    pub(super) fn may_miss_more(&mut self, name: Option<TokIx>, group: &[DeclId], e: &ScopeError) {
    pub(super) fn not_meant_either(
    pub(super) fn the_nearest_in(&self, table: &ModuleExports, name: &str) -> Option<home::Hint> {
    pub(super) fn the_nearest_module_in(
    pub(super) fn unbound(&self, text: &str) -> NotInScope {
    pub(super) fn unbound_at(&self, text: &str, start: usize, at: Span) -> NotInScope {
    pub(super) fn unbound_if_told(&self, text: &str) -> NotInScope {
    pub(super) fn unless_a_sign_was_bound(&self, refusal: ScopeError, within: Span) -> ScopeError {
    pub(super) fn with_a_dash(&self, text: &str) -> Option<crate::message::Parts> {
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
//!
//! The words are made of the data, in `matter/scope.rs`.
//! What antt knows of a name that nothing binds, as data ([`NotInScope`]; docs/elaborator/messages-as-data.md).
/// `confirmed` gives way to any near name but `Foo` itself.
/// `Foo-a` read as the `a` of a module `Foo`.
/// `Foo` and `a` of `Foo::a`, `Foo-a`, `Foo·a` or `Foo_a`. `None`: the name has a dot or a hole, or no joint inside it.
/// Whether `Foo.a` is a better guess for `written`, `Foo-a`, than the `nearest` name. It is not if that differs from `written` in joints and case alone. One that no table has
fn at_its_first_joint(name: &str) -> Option<(&str, &str)> {
fn goes_before(nearest: Option<(Near, &str)>, written: &str, confirmed: bool) -> bool {
impl Scoper<'_, '_> {
pub(super) struct Free {
struct Below {
use crate::fixity::Operators;
use crate::matter::scope::{self as home, Guess, HowToBind, NotInScope, Unbound};
use crate::nearest::Near;
use super::*;
}
}
}
}
}
