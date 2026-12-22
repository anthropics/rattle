






























































































                            body: c.body,
                            lhs: c.lhs.clone(),
                            span: c.span,
                            where_: below.by_ref().take(c.where_.len()).collect(),
                        .collect(),
                        .map(|c| Clause {
                        })
                    "named `{}`, a name {} {}, anchored at {}",
                    (clauses.iter_mut()).for_each(|c| todo.append(&mut c.where_));
                    a == b
                    at.in_words()
                    clauses: (clauses.iter())
                    continue;
                    crate::names::shown(&g.text),
                    defines,
                    defines: *defines,
                    file: self.file,
                    fixity,
                    g.by,
                    if g.given { "gave" } else { "generated" },
                    index,
                    name: *name,
                    names,
                    names: names.clone(),
                    opened,
                    openee,
                    openee: *openee,
                    public,
                    record,
                    record,
                    record: *record,
                    span: toks.span(tok),
                    todo.extend(g.below().rev().map(Down));
                    todo.push(Up(g));
                    ty: *ty,
                &ScopedKind::Ruleset { name, list } => ScopedKind::Ruleset { name, list },
                (GlobalKind::Con { sort: a }, GlobalKind::Con { sort: b }) => a == b,
                (GlobalKind::Field { record: a, .. }, GlobalKind::Field { record: b, .. }) => {
                )
                ..
                ..Sealing::default()
                // (no record stands before it in the list, so it is nobody's field. antt's own scope checker gives no such list)
                _ => false,
                anchor,
                anchor,
                ast: g.ast.clone(),
                by: &g.by,
                by: &g.by,
                Down(g) => {
                file,
                fixities: g.fixities.clone(),
                fixity,
                format!(
                hint: &g.text[..g.hint_len as usize],
                index,
                instance,
                kind,
                kind,
                let at = self.toks.span(g.tok);
                levels: g.levels.clone(),
                modules: g.modules.clone(),
                name: &g.text,
                name: toks.text(tok).to_string(),
                None => continue,
                None => GlobalKind::Def,
                opened,
                opened: g.opened.clone(),
                private: g.private,
                public,
                ScopedKind::Data(_)
                ScopedKind::Data(d) => ScopedKind::Data(d.clone()),
                ScopedKind::Function { clauses, .. } => {
                ScopedKind::Function { name, ty, clauses } => ScopedKind::Function {
                ScopedKind::Mutual(_) => ScopedKind::Mutual(below.collect()),
                ScopedKind::Mutual(members) => todo.append(members),
                ScopedKind::Open {
                ScopedKind::Record(r) => ScopedKind::Record(r.clone()),
                sealing: g.sealing.clone(),
                site: Site {
                Some(record) => GlobalKind::Field {
                Some(s) => GlobalKind::Con { sort: s },
                span: toks.span(*tok),
                Up(g) => g,
                | ScopedKind::Open { .. }
                | ScopedKind::Record(_)
                | ScopedKind::Ruleset { .. } => {}
                }
                }
                }
                } => ScopedKind::Open {
                },
                },
                },
                },
            != Sealing {
            ..o.clone()
            // (the copies of the groups below it, in their order)
            _ => &[],
            _ => Some(&self.name),
            _ => Vec::new(),
            _ => {}
            _ if self.name.is_empty() => None,
            clippy::disallowed_methods,
            continue;
            done.push(Scoped {
            Down(&'a Scoped),
            entered.push((tok, id));
            false => GlobalKind::Def,
            false => NoteKind::PatternRead,
            field: None,
            fixity,
            GlobalKind::Con { .. } => match last_sort {
            GlobalKind::Field {
            GlobalKind::Record => last_record = Some(gid),
            GlobalKind::Sort => last_sort = Some(gid),
            head: OpenedFrom::UsedBehind(Default::default()),
            id
            k => k,
            kind,
            labels,
            labels: Vec::new(),
            let g = match step {
            let id = globals.push(GlobalEntry {
            let kind = match &g.kind {
            let mut below = done.split_off(done.len() - g.below().count()).into_iter();
            let of_one_type = match (row.kind, kind) {
            let row = globals.get(*g);
            match &mut g.kind {
            name: name.to_string(),
            name: toks.text(*tok).to_string(),
            None => crate::names::Origin::Written(anchor),
            None => id.to_string(),
            of_one_type && row.name == toks.text(*tok)
            OpenedFrom::Used(_, passes) => passes.rows().map(GlobalId).collect(),
            OpenedFrom::UsedBehind(all) => all.lines.clone(),
            OpenedFrom::UsedBehind(all) if all.of_the_header => None,
            OpenedFrom::UsedBehind(all) if self.name.is_empty() => &all.paths[..],
            operator: false,
            reason = "of the rows that this call has just entered, for the names of a group that was refused"
            row,
            site: Site {
            Some((_, g)) => crate::names::Origin::Generated {
            Some((_, g)) if g.given => crate::names::Origin::Given {
            Some(g) => {
            true => GlobalKind::Bundle,
            true => NoteKind::VariableLikeAConstructor,
            Up(&'a Scoped),
            || (self.of_the_header, &self.paths) == (other.of_the_header, &other.paths)
            || matches!(self.head, OpenedFrom::Used(..) | OpenedFrom::UsedBehind(_))
            }
            }
            }
            } => match last_record {
            });
            });
            },
            },
            },
            },
            },
            };
            };
            };
        !self.labels.is_empty()
        !self.opaque && self.unfolding.is_empty()
        #[expect(
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        (!further_in.is_empty()).then(|| here.into_iter().cloned().chain(taken).collect())
        (self.field_opened.iter().flatten()).flat_map(|line| &line.names)
        (self.pattern, self.instance)
        (self.spelling().into_iter()).chain(listed.iter().map(|it| &*it.1))
        )]
        *self
        _covered: &[String],
        _err: &ScopeError,
        _err: &ScopeError,
        _globals: &mut GlobalTable,
        _globals: &mut GlobalTable,
        _globals: &mut GlobalTable,
        _group: Option<TokIx>,
        _group: Option<TokIx>,
        _names: &[(String, GlobalId)],
        _names: Vec<(String, Passes)>,
        _others: &[(GlobalId, Option<Fixity>)],
        _own: &[(String, Option<Fixity>)],
        _qualifiers: &[(String, String)],
        _so_far: &Scoped,
        _toks: Toks<'_>,
        _toks: Toks<'_>,
        _toks: Toks<'_>,
        _unlisted: Vec<antt_text::show::Behind>,
        Announced::Now(group)
        at.holds_in(self.src)
        at.is_a_place_of(self.src, self.toks.handles.len())
        clauses: Vec<Clause>,
        defines: Option<TokIx>,
        done.pop().expect("the root's copy")
        enter_unscoped(toks, globals, file, names)
        enter_unscoped(toks, globals, file, names)
        enum Step<'a> {
        false
        false
        false
        false
        false
        FieldOpened {
        file: FileId,
        file: FileId,
        globals: &mut GlobalTable,
        globals: &mut GlobalTable,
        globals: &mut GlobalTable,
        globals: &mut GlobalTable,
        group.declares(&mut |tok, kind| {
        group: &Scoped,
        group: &Scoped,
        group: Scoped,
        head_parts: Vec<Span>,
        if out.iter().any(entered) {
        let (here, further_in): (Vec<_>, Vec<_>) = all.iter().partition(|o| o.under as usize <= k);
        let (mut todo, mut done) = (vec![Down(self)], Vec::new());
        let anchor = self.toks.span(t);
        let each = |o: &&OpenedHere| Vec::from_iter(o.spellings().map(|name| taken(o, name)));
        let entered = |(_, g): &(TokIx, GlobalId)| {
        let gid = globals.push(GlobalEntry {
        let instance = self.instance;
        let kind = match *kind {
        let kind = match is_a_warning(&self.said) {
        let labels = Vec::new();
        let listed = match &self.head {
        let mut entered = Vec::new();
        let mut todo = std::mem::take(&mut self.where_);
        let taken = further_in.iter().flat_map(each);
        let taken = |o: &OpenedHere, name: &str| OpenedHere {
        let unread = false;
        list: TmRef,
        match &self.head {
        match (id.unwritten_number()).and_then(|n| self.toks.nth_generated(n)) {
        match kind {
        match self {
        match self.bundle {
        match self.toks.generated(t) {
        name: TokIx,
        name: TokIx,
        names: &[(TokIx, GlobalKind, Option<Span>)],
        names: &[(TokIx, GlobalKind, Option<Span>)],
        names: Vec<OpenedName>,
        NamesOnly { file, unread }
        None
        None
        None
        Note::new(self.at, kind, &self.said)
        Ok(())
        Ok(entered)
        openee: TmRef,
        out.push((*tok, gid));
        pats: Vec<ArgPat>,
        record: Option<GlobalId>,
        self.0 >= antt_tree::rows::Block::NAMED && self.0 < u32::MAX - 1
        self.said.ends_with(A_PRINTED_BLANK)
        self.src
        self.toks
        self.toks.binder_id(t)
        self.toks.declared(self.src, t)
        self.toks.lines(self.src)
        self.toks.span(t)
        self.toks.text(self.src, t)
        self.unread = true;
        Some(self.field_opened.get(k)?.as_ref()?.public)
        std::ptr::eq(self, other)
        Toks { src, toks }
        toks: Toks<'_>,
        toks: Toks<'_>,
        toks: Toks<'_>,
        toks: Toks<'_>,
        true
        true
        ty: TmRef,
        use crate::report::{Note, NoteKind, is_a_warning};
        use Step::{Down, Up};
        while let Some(mut g) = todo.pop() {
        while let Some(step) = todo.pop() {
        }
        }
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
        };
        };
        };
        };
        };
    ) -> Announced {
    ) -> Option<FieldsOpened> {
    ) -> Result<(), ScopeError> {
    ) -> Result<Vec<(TokIx, GlobalId)>, ScopeError> {
    ) -> Result<Vec<(TokIx, GlobalId)>, ScopeError>;
    ) -> Vec<(TokIx, GlobalId)> {
    ) -> Vec<(TokIx, GlobalId)> {
    ) {
    ) {
    ) {
    ///
    ///
    ///
    ///
    /// ([`crate::names::NameTable`] makes them for another front end), but each one's span must lie
    /// ([`PatternRead`]), and how its terms read a dotted name. Most of it is worth saying if the group is refused. By default nothing is done with them.
    /// ([`ScopedKind::Open`]), and the session refused its value for an error that may be the user's, and has reported it. False where the `open` only depends on what was not
    /// (`crate::build::Group::no_unfolding_help` says which). Always false for a group that is read from a text
    /// (`crate::build::Group::set_abstract`)
    /// (`Scoper::opened_came_to_nothing`). The default answers `false`.
    /// (a name already visible — a duplicate — is left out); the group's head name (definition,
    /// (a qualifier, or the library that a whole name begins with) and no bare name ([`Scoper::unfolded`]). By default nothing is done
    /// (constructors that share a spelling) and those whose first segment an `open` line or a declaration anywhere in the file takes
    /// [`GlobalKind::Field`]'s `opened`, of the field `k`.
    /// [`OpenedFrom::lines`], each once
    /// [`Self::spelling`]; of an entry with no name, the names that it lists.
    /// [`Tokens::declared`]
    /// [`Tokens::text`]
    /// `all` in the parameters of the block number `k`: a name from further in is taken, and nothing is written by it. `None`: there is none.
    /// `covered`: the texts `Q.x` that are no way to the `x` of the module behind `Q`, since `Q` also means an item that has a member `x`.
    /// `f = e`
    /// `f p̄ = e` / `x ⊕ y = e`: one pattern per argument place, left to right (for an operator,
    /// `group` is the token naming the group (for the report); `names` are only those to enter
    /// `module _` block around it. Somewhere in the group such a spelling means the variable, and hides what stands further out: a
    /// `module _` blocks around it (`Scoper::with_the_blocks_lines` has their places): the body, and not the type, is elaborated with them unfolded
    /// `mutual` block's own `Sealing`: every other group, and each member of a block, has the default, which also answers
    /// `None`: the value was not typed. That is the default, for a reading that elaborates nothing.
    /// `opaque` and the `unfolding` line as written on a function's signature; the default (neither) on every other kind
    /// `pattern` and `instance`
    /// `qualifiers`: each qualifier of the header from which a path goes down the `mod` lines, with the whole name of its module. Left out: one whose
    /// `record`: the declared record that a front end says the value is of. A text says none
    /// `unfolding K = (f, g)`: it declares its symbol alone, and takes nothing of its blocks; its type is a blank ([`crate::build::Group::bundle`])
    /// `where`-bound groups in order, scoped with this clause's pattern variables as extra
    /// a `ruleset S = L`: nothing for the kernel — the session reads the members off `list`, a rewriting form's list
    /// A declaration group failed scope checking and the scope checker is going on with the next
    /// a host lends it to some term of the group ([`crate::ast::Guest::lent`])
    /// a parameter of the enclosing `module _` blocks, counted from the first of the outermost
    /// a signature and the clauses that followed it
    /// a variable that a host lends behind a name, or whatever it lends behind a variable's, or lends or brings under a name of the prelude's
    /// Admit a scoped group (elaborate it, hand it to the kernel), entering the globals it
    /// Admit every group kept so far, in the order they were offered. The scope checker calls it
    /// admitted, where a limit was met, or where antt broke. On true, one row is entered for its names
    /// also of a qualifier whose module has no row that this file sees. By default nothing is done with them.
    /// an `as` name, whether it denotes one item or several, and the first segment of each qualifier. Unlike what `brought` is told,
    /// an `open t use {…}`: the session checks that the opened value `openee` (scoped at the open's own depth, in this group's arena) is of a
    /// an item that a `use` line among the declarations brought, or one that passes terms
    /// and the modules below it alone
    /// anywhere in the file's text, not even as a part of a longer word, so nothing in it declares, binds or hides one; and none is
    /// Asked once for each `open` line of a block, right after its group is admitted and before its names are bound.
    /// Asked once for each `open` line of a block, right after its group is admitted, which is never kept. True if the line defines nothing
    /// at the line. Nothing is reported. `None`: they were not found, or nothing is typed here.
    /// bare name. Each has a fixity that is in scope in the whole file, which is given with it, or is closed and needs none (spec
    /// before it has a group admitted at once, and at the end of the file.
    /// blocks. `own` are spellings that the file itself declares at its top level, `others` are among what `brought` was told by a
    /// brought unasked. `under_a_name`: the modules that the header brings in under a name already. Such a module can have no second
    /// By default nothing is done with them.
    /// Called after [`Admit::ends`] with more refusals, each beside the place of its refused declaration's name. Ignored by default.
    /// constructors declared before it visible as `Head::Sibling`, except where other types' constructors are meant
    /// creates in the table and reporting them by the token that names each, so that later
    /// declarations see them.
    /// declares may declare them, keep the group and admit it later, so that the scope checker
    /// default nothing is done with them.
    /// definition that it names there. They have passed the tests by which such a line is read. The spelling names a sealed definition. And it
    /// definition with projections) the group admits the value as a definition under that name, which no text can write: it has the type
    /// each field's type binds the earlier fields
    /// Either it keeps the group to admit it later, at [`Admit::admit_kept`] at the latest, or it
    /// Empty for a `where`-bound function's group, whose clause's group lists them, and for a group
    /// first a failure is reported where nothing is defined. With `defines` (a value that is more than a variable or a
    /// first segment something in the file takes, and one whose line comes to its module through a row of another.
    /// fixities declared for the group's names in their block (exported with the names)
    /// For `*`, as [`OpenedName::ahead`]: the place of the `*`, and the row of the first field that it brings, which tells the record.
    /// For a path that a host lends: the parameter of the blocks that its first name means, counted as in `head`. None if that name means no parameter.
    /// for each of those names, the fixity that the record's body declares
    /// goes on to the next group meanwhile. By default every group is to be admitted now.
    /// group. `err` is the group's own error, already recorded, or — of kind `NotChecked` — a note
    /// has refused and reported it already. The group does not come back.
    /// how many names came before one that is also a member of the type reached so far, if one did
    /// how many names of the text the paths read; together they mean `means` with the projections `fields`
    /// how many of the group's blocks stand around its line: their parameters do not see the name
    /// how many of those lead to `means`: fewer than `read` where the last path only adds fields to the thing that it stands behind
    /// if its row of that module's table has the right; either, if the file's module is the definition's own or stands below it. By
    /// in `src` on character boundaries, since text is sliced from it.
    /// it is abstract: it equals its body only where a declaration unfolds it. In text every definition is, unless it is
    /// it is an `axiom`: a signature with no clause, which is admitted by its type alone and which
    /// it. `scope` gives what the text's own scope covers ([`OwnScope::spell`]), and is asked only where there is such a line. By default nothing is done.
    /// it. A group below the line has them in its list ([`Scoped::opened`]); this says them also where no group follows. By default nothing is done with them.
    /// its holes first, then any further arguments); the spans of `f`'s name parts as written
    /// its list; none for `*`
    /// leading locals; each is visible to the later ones and to `body` as `Head::Where`. The block's `open` lines stand among them
    /// level parameter names in scope for it (enclosing modules' first)
    /// library, say. It follows from the group's text and the blocks' alone. By default nothing is done with them.
    /// marked `abbrev`; then it has no symbol of its own, and unfolds wherever all that its line names does (with
    /// marked `instance`. The one mark that a member of a `mutual` block or a `where`-bound function has for itself
    /// marked `pattern`: its name may head a pattern
    /// marked `unfoldable`: whoever can name it may unfold it. Any other abstract definition is unfolded in its own module
    /// may be unfolded by that spelling: a bare one, if some `use` line brought the definition with the right to; one behind a qualifier,
    /// may not take it, if it is a [`OpenedHere::spelling`]. Set by the session when it admits the group; `false` as the scope checker hands the list over. (It says nothing of an
    /// module has that they brought under the qualifier `Q`, each with what it denotes, less those that denote more than one thing
    /// names — token and the kind the CST gives it — so that later declarations referring to them
    /// needs none, and it shares no name part with another operator of the file or of its imports
    /// no line, everywhere). A group that is handed over as data is abstract only if its maker says so
    /// nobody would edit it, so antt spares two of the runs that add advice to a refusal
    /// not marked `pub`: its names are for its module and the modules below it. Each member of a `mutual` block says
    /// nothing can unfold. It is then `opaque`, not `unfoldable`, and unfolds nothing
    /// nothing is done with them.
    /// number of level parameters it declares (the leading ones of `levels`, in the same order).
    /// Of a row of another module. The first answer is kept for all files.
    /// of group
    /// Of the row of a function's group.
    /// Offer a scoped group. A session that can tell from the group's syntax which names it
    /// one ("one name per module in a file"). By default nothing is done with them.
    /// operator of the blocks' own, which is written by its own name in any case.)
    /// per field: the `open` line under it
    /// per field: the fixity the body declared for it, if any
    /// per field: the token that binds it in the later fields' types: its label's own, unless `as` parts the two
    /// per field: whether it is marked `pub`
    /// record opens a field. Empty: go by the text. For the `*` of a record's own line: the one name under which the field comes.
    /// record type which has the fields; `names` is the list, which has at least one name. Under the
    /// record type with no name has no entry, nor has a name whose line was not typed
    /// resolve, and report the group however the admitter reports things. The default only enters
    /// Said after [`Admit::ends`]: items of the file that its named blocks pass on, each with its path there.
    /// Said after that: each definition marked `instance` that a line brings under a bare spelling. The session may enter rows in `globals` for them. By default nothing is done.
    /// Said before [`Admit::brought`]: those of its names that pass levels, with what each passes, sorted; and more names, which are not listed. By default nothing is done with them.
    /// Said between the two: of those spellings, the first segments of the qualifiers, sorted, each once. By the header's text alone too:
    /// Said just after [`Admit::rebinds`]: how the group's patterns read a bare name that their author may have meant otherwise
    /// Said just before [`Admit::rebinds`]: every spelling that a binder in the group's own text binds, at any depth, or a parameter of a
    /// Said just before [`Admit::rebinds`]: the names of the parameters of the `module _` blocks around the group, all of them. Of all that
    /// Said just before a group is offered ([`Admit::announce`]): of what [`Admit::header_brings`] was told, and of the names
    /// Said right after [`Admit::brought`], for what a refusal proposes: each bare spelling under which a line brings a definition marked `pattern`, with that definition. By default
    /// Said right after [`Admit::brought`]: of those spellings, the ones that an `unfolding` line of the file may write, each with the
    /// Said right after [`Admit::brought`]: the operators that can be used in operator form wherever they are written in the file's own
    /// Said right after [`Admit::can_stand_on_a_line`]: a few names that a new line `use lib.A as X` of the file could take. None occurs
    /// Said right before [`Admit::brought`], with what else the header says of words: every spelling that a `use` line of the header brings, sorted, each once: a name, its own or
    /// Said when a file's own text has been read to its end, or to where it stopped: each `use` line that was advised for the text, in a refusal or in a note, is now spelled for
    /// Said where the scope checker itself has refused an `open` line, right after [`Admit::unscoped`], which is told of one row alone: the names of the line's list
    /// scoped like any expression, and enters them in `S`'s row
    /// scoped under the parameters, with the declaration's (and a mutual block's) sorts and the
    /// several names sharing one type
    /// so for itself; for the block's wrapper, which takes no `pub`, it is always `false` (`Scoper::marks`).
    /// some group was refused, so not every name of the text was read
    /// Somewhere in the group such a spelling means the variable. By default nothing is done with them.
    /// sort, record) carries the span of its written signature (`f {ℓ} : (x : A) → B`, name through
    /// spelled like it. And the operators among the parameters and the definitions of the blocks around it.
    /// such a field by its name, unless the line was refused: the reader binds such a name, so it is listed, and it only hides what is
    /// text", "named `x`, a name Rattle generated, anchored at bytes 3..9".
    /// that `open` lines have brought ([`Scoped::opened`]), those that a binder in the group's own text binds, at any depth, or a parameter of a `module _` block that it stands in.
    /// that is handed over as data
    /// that it was not checked, for an error reported elsewhere ([`ScopeErrorKind::NotChecked`]). Enter the group's
    /// that the file's own blocks and binders did not bind there yet. The line binds them all the same, for the rest of its block (`Scoper::enter_failed_open`), and each hides what is spelled like
    /// that the table gave out. What may be reported at; only the first may be sliced.
    /// that the value synthesizes, and unfolds everywhere. Without, nothing is admitted
    /// The binder `id` in words, for a message to whoever built the tree: "named at byte 12 of this
    /// the definitions named on the `unfolding` line under its signature, each with the place of its name, and then those on the lines of the
    /// the enclosing `module _` blocks, outermost first, each with its telescope scoped into
    /// the field's entry (its projection function `R.f`); of a line that the scope checker refused, the row that stands for its value. A label of a
    /// the field's name in its record
    /// the field's row, which has its fixity; none for a label of a record type with no name
    /// the fields of the groups that it stands in, outermost first
    /// The fields that an `open` line of a `where` block or of a record's body brings, asked before the text below the line is read. `so_far` is the function or the record, cut off
    /// The file has been read to its end, or to where it stopped.
    /// The file's header is read, and no declaration yet. `names` are the spellings that its `use` lines brought, and `Q.x` for what a
    /// The file's source text.
    /// the fixity that a record on the way declares for the name under which it lists the field; it goes before the row's
    /// the fixity that is in force for the name where the group stands, if one is
    /// the group binds they alone are in scope where its `unfolding` line stands, and there they hide the first segment of a dotted name
    /// The group is to be admitted now ([`Admit::admit`]).
    /// The group's own text binds this spelling (`Declared::rebinds`): the field is never printed by it, yet an unnamed binder still
    /// the head of the opened value; or the operator itself; of a refused line, the row that stands for its value
    /// The id of the binder whose name is token `t`.
    /// the items behind a module's name that such a line brought, or those of them that pass terms
    /// the labels of the opened value's projections, in order, and then the field's
    /// The labels of the projections by which the kernel comes to the field from the head of the value, for prints. They are more than the text writes where a
    /// the line was read with the header, and not where declarations are read; or the name is a named block's
    /// the members were scoped with each other's names visible as siblings
    /// the name is an operator's, and can be used in operator form where the group stands: a fixity for it is in force or it
    /// The name stands for a field: an `open` line brought it, or a host lends it as a path. Or a `use` line brought it ([`OpenedFrom::Used`], [`OpenedFrom::UsedBehind`]).
    /// the name that the field gets where the `open` stands: the same token where there is no `as`
    /// The name, for whoever asks what a spelling means at the place. None for a qualifier of the header, of which the header is asked: it is listed only
    /// the name, if it was read as a constructor: the refusal at that very place says so too, since its line is often read alone
    /// the names that `open` lines above the group brought and that are in force where it stands: a text about the group writes
    /// The names that the `open` lines list.
    /// the names.
    /// The number of a `module` line's block. `Builder::module_group` never gives it.
    /// The rows that list the arguments which it passes.
    /// The session has taken the group, and these are its names, for the scope checker to bind.
    /// the type after the colon: indices then `Type ℓ`
    /// The view of a source text and its tokens. The tokens need not come from antt's lexer
    /// these go by the file's text alone, whatever the modules that it names hold. Among them are the prelude's names that the file declares, or opens outside `where` blocks.
    /// this group's arena — the leading local context of every term below (spec §4.12) — and the
    /// told only if this definition takes no explicit argument
    /// too. So each means that one item wherever it is written in the file's own blocks. By default nothing is done with them.
    /// True for an `abbrev` with no `unfolding` line, which unfolds everywhere. Ask it only of a function's or a
    /// true.
    /// Two groups share exactly the parameters of the modules they have in common.
    /// type), constructors and fields none yet.
    /// What [`Admit::fields_ahead`] said of it, which the declaration's own check must find too. `None`: nothing was said, or the name needs no fixity from its field.
    /// what stands for them in a group's key
    /// Where the name that is token `t` comes from.
    /// Where token `t` stands; for a name that stands in no text, its anchor.
    /// Whether [`Admit::brought`] may lack names behind a qualifier for which [`Admit::names_pass`] has an entry.
    /// Whether `at` is a place that something of these tokens' table can stand at: a range of the source text ([`Toks::holds`]), or a ticket
    /// Whether `at` is a range of the source text on character boundaries: what may be sliced.
    /// Whether a definition whose body is refused may stand by its signature. If so, one whose clauses do not scope is offered with the refusal for its body.
    /// Whether it prints terms or gives advice. If not, the header's words and [`Admit::can_stand_on_a_line`] are left out.
    /// Whether it says more than `instance`.
    /// Whether it says that `?0` was read as a blank: a group is told so once.
    /// Whether the kernel holds `g` shut, so that naming it on an `unfolding` line does something.
    /// while some path behind it passes terms, and a checked file is not held to that.
    /// with them.
    /// §2.4). By default nothing is done with them.
    Alias,
    clippy::large_enum_variant,
    Data(DataDecl),
    file: FileId,
    file: FileId,
    fn a_refused_open_binds(&mut self, _names: &[&str]) {}
    fn admit(
    fn admit(
    fn admit_kept(
    fn announce(
    fn binds(&mut self, _all: crate::elab::Binds) {}
    fn blocks_bind(&mut self, _spellings: Vec<String>) {}
    fn blocks_pass_on(&mut self, _all: Vec<(GlobalId, String)>) {}
    fn brought(
    fn can_stand_on_a_line(&mut self, _names: Vec<(String, OnALine)>) {}
    fn clone(&self) -> Scoped {
    fn drop(&mut self) {
    fn ends(&mut self, _toks: Toks<'_>, _globals: &mut GlobalTable) {}
    fn eq(&self, other: &UsedBehind) -> bool {
    fn fields_ahead(
    fn fields_of_the_open(&mut self) -> Option<FieldsOpened> {
    fn free_for_a_use_line(&mut self, _names: &[String], _under_a_name: &[String]) {}
    fn from((row, fixity): RowOpened) -> FieldOpened {
    fn header_brings(&mut self, _says: crate::elab::HeaderSays) {}
    fn held_as(&self, _g: GlobalId) -> Option<HeldAs> {
    fn instances_brought(&mut self, _: Vec<(GlobalId, Passes)>, _globals: &mut GlobalTable) {}
    fn is_sealed(&self, _g: GlobalId) -> bool {
    fn names_pass(
    fn operators(
    fn patterns_brought(&mut self, _names: Vec<(String, GlobalId)>) {}
    fn patterns_read(&mut self, _said: Vec<PatternRead>) {}
    fn prints(&self) -> bool {
    fn prints(&self) -> bool {
    fn qualifiers_begin_with(&mut self, _heads: &[String]) {}
    fn rebinds(&mut self, _spellings: Vec<String>) {}
    fn refused_bodies_stand(&self) -> bool {
    fn refused_the_open(&mut self) -> bool {
    fn refused_too(&mut self, _more: Vec<(Span, ScopeError)>) {}
    fn takes_names_unlisted(&self) -> bool {
    fn takes_names_unlisted(&self) -> bool {
    fn the_advised_lines_go_by<'s>(&mut self, _scope: &dyn Fn() -> &'s OwnScope) {}
    fn unscoped(
    fn unscoped(
    for (tok, kind, _) in names {
    Function {
    Global(GlobalId),
    globals: &mut GlobalTable,
    Lent,
    let mut last_record: Option<GlobalId> = None;
    let mut last_sort: Option<GlobalId> = None;
    let mut out = Vec::with_capacity(names.len());
    matches!(message.matter(), Some(Matter::Scope(found)) if matches!(**found, Finding::RecordOfAnOpenIsNotTold { .. } | Finding::RecordOfAnOpenedFieldIsNotTold))
    Mutual(Vec<Scoped>),
    names: &[(TokIx, GlobalKind, Option<Span>)],
    Now(Scoped),
    Open {
    out
    Parameter(u32),
    Patterns {
    pub a_member: Option<usize>,
    pub always: bool,
    pub ast: Ast,
    pub at: Span,
    pub axiom: bool,
    pub body: TmRef,
    pub bound_in_the_group: bool,
    pub bundle: bool,
    pub cons: Vec<ConDecl>,
    pub const OF_THE_LINE: ModuleId = ModuleId(u32::MAX);
    pub field: Option<GlobalId>,
    pub field: TokIx,
    pub field_binders: Vec<TokIx>,
    pub field_fixities: Vec<Option<Fixity>>,
    pub field_opened: Vec<Option<FieldLine>>,
    pub field_public: Vec<bool>,
    pub fields: &'s [String],
    pub fields: Vec<(TokIx, TmRef)>,
    pub fixities: Vec<(TokIx, Fixity)>,
    pub fixities: Vec<Option<Fixity>>,
    pub fixity: Option<Fixity>,
    pub fixity: Option<Fixity>,
    pub fn bare(&self, t: TokIx) -> &'a str {
    pub fn binder_id(&self, t: TokIx) -> BinderId {
    pub fn by_an_open(&self) -> bool {
    pub fn everywhere(&self) -> bool {
    pub fn holds(&self, at: Span) -> bool {
    pub fn is_a_place(&self, at: Span) -> bool {
    pub fn listed(&self) -> impl Iterator<Item = &OpenedName> {
    pub fn new(file: FileId) -> NamesOnly {
    pub fn opened(&self, k: usize) -> Option<bool> {
    pub fn origin(&self, t: TokIx) -> crate::names::Origin<'a> {
    pub fn span(&self, t: TokIx) -> Span {
    pub fn src(&self) -> &'a str {
    pub fn text(&self, t: TokIx) -> &'a str {
    pub fn tokens(&self) -> &'a Tokens {
    pub head: OpenedFrom,
    pub instance: bool,
    pub kind: ScopedKind,
    pub labels: Vec<String>,
    pub labels: Vec<String>,
    pub lent: bool,
    pub levels: Vec<TokIx>,
    pub lhs: ClauseLhs,
    pub means: Lent<'t>,
    pub modules: Vec<(ModuleId, Vec<Binder>, u32)>,
    pub name: String,
    pub name: TokIx,
    pub name: TokIx,
    pub name: TokIx,
    pub names: Vec<OpenedName>,
    pub names: Vec<TokIx>,
    pub no_help: bool,
    pub opaque: bool,
    pub opened: Vec<OpenedHere>,
    pub operator: bool,
    pub params: Vec<Binder>,
    pub params: Vec<Binder>,
    pub pattern: bool,
    pub private: bool,
    pub public: bool,
    pub read: usize,
    pub row: Option<GlobalId>,
    pub said: String,
    pub sealing: Sealing,
    pub span: Span,
    pub there_only: bool,
    pub through: Option<u32>,
    pub ty: TmRef,
    pub ty: TmRef,
    pub ty: TmRef,
    pub under: std::sync::Arc<[TokIx]>,
    pub under: u32,
    pub unfoldable: bool,
    pub unfolding: Vec<(Span, GlobalId)>,
    pub unread: bool,
    pub where_: Vec<Scoped>,
    pub(crate) ahead: Option<(Span, Option<GlobalId>)>,
    pub(crate) ahead: Option<RowOpened>,
    pub(crate) constructor: Option<crate::matter::NamedItem>,
    pub(crate) fn above(all: &[OpenedHere], k: usize) -> Option<Arc<[OpenedHere]>> {
    pub(crate) fn as_a_note(&self) -> crate::report::Note {
    pub(crate) fn described(&self, id: BinderId) -> String {
    pub(crate) fn is_named(self) -> bool {
    pub(crate) fn is_of_a_printed_blank(&self) -> bool {
    pub(crate) fn kind(&self) -> GlobalKind {
    pub(crate) fn lines(&self) -> std::sync::Arc<crate::span::LineMap> {
    pub(crate) fn lines(&self) -> Vec<GlobalId> {
    pub(crate) fn marks(&self) -> (bool, bool) {
    pub(crate) fn new(src: &'a str, toks: &'a Tokens) -> Toks<'a> {
    pub(crate) fn speaks_of_a_body(&self) -> bool {
    pub(crate) fn spelling(&self) -> Option<&str> {
    pub(crate) fn spellings(&self) -> impl Iterator<Item = &str> {
    pub(crate) in_a_key: std::sync::OnceLock<antt_text::hash::Digest>,
    pub(crate) lines: Vec<GlobalId>,
    pub(crate) of_a_constant: Option<GlobalId>,
    pub(crate) of_the_header: bool,
    pub(crate) paths: Vec<(GlobalId, String, Passes)>,
    pub(super) reached: usize,
    reason = "made once for a group and taken apart at once: a box would be an allocation for each group, for nothing"
    Record(RecordDecl),
    Ruleset {
    src: &'a str,
    Taken(Vec<(TokIx, GlobalId)>),
    toks: &'a Tokens,
    toks: Toks<'_>,
    use crate::matter::{Matter, scope::Finding};
    Used(GlobalId, Passes),
    UsedBehind(Arc<UsedBehind>),
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
#[derive(Clone)]
#[derive(Clone)]
#[derive(Clone, Debug, Default, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq, Default)]
#[derive(Copy, Clone)]
#[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Debug, Hash)]
#[derive(Debug, Default)]
#[expect(
) -> Vec<(TokIx, GlobalId)> {
)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What the scope checker hands on, group by group, and to whom ([`Admit`]).
///
///   definition, as a path library's is, may have meant a match. Told once for a spelling, of the first such variable, whatever the
///   group is refused for.
///   the refusal is that the constructor does not fit that very place (`there_only`): most such patterns are meant.
/// ([`GlobalTable::rewind`]).
/// - *As a constructor,* because one of that spelling is in scope. Whoever wrote `f no = …` may have meant a variable. Told only where
/// - *As a new variable,* though the spelling means an item there (a definition, a type). Whoever wrote `f refl = …` where `refl` is a
/// [`FieldOpened::row`] and [`FieldOpened::fixity`].
/// A constructor's `sort` is the group's sort entered just before it, and a field's `record` the group's record. When a data type declares one
/// A declaration group ready for elaboration, with its own term arena. It, its kind and a clause are compared and
/// A name that an `open` line brought ([`Scoped::opened`]). Or a parameter or a definition of the enclosing `module _` blocks that is an operator
/// An anonymous parametrized block the group stands in.
/// and can be used in operator form where the group stands: then `head` is that, there are no `labels`, and there is no `field`. Or, likewise but no `operator`, the names by which a host's
/// and for the same reason.
/// And that `M.d.x` was read as a projection, told only where `M.d` is refused as no record (`there_only`). And that `T.below` was read as a derived definition, where `T` has such a constructor too. And that `?0` was read as a blank and not as a hole: told whether or not the elaborator refuses the group (`always`),
/// constructor name twice, only the first is entered: a name may mean at most one constructor of a
/// Copied by a loop, as [`crate::ast::Pat`] is. The derived `Clone` recurses as deep as `where` blocks
/// data type. Likewise a record's field.
/// Enter the names of a group that failed scope checking into the table (for [`Admit::unscoped`]).
/// How a dotted name begins that is read by what a host lends ([`Scoper::lent_as`]).
/// How a pattern read a bare name ([`Admit::patterns_read`]): the name's place, and a sentence that says what it was read as.
/// nest, and a front end may copy what it has built on a thread with little stack.
/// once for a group.
/// One for each name of an `open`'s list ([`Admit::fields_of_the_open`]).
/// One name of an `open`'s list: `f`, or `f as h`.
/// Operators, each with its fixity if it has one ([`Admit::operators`]).
/// Paths, each with its item and what it passes, in the order of the items. The groups in the line's scope share it.
/// printed by loops (`scope/nested.rs`).
/// text writes a definition or a variable ([`crate::session::entry::GuestScope`]).
/// The `open` line under a field of a record.
/// The field that a name of an `open`'s list names, as the value's type says.
/// The groups in its `where` block, and those in theirs, are freed by a loop, as [`crate::ast::Pat`] is
/// The head of a value that an `open` line opened, or an operator of the blocks' own ([`OpenedHere`]).
/// The note on a printed blank such as `?0`, without the quoted blank that it begins with.
/// the scope checker reads a whole text by its own rules, with the tables that the real check is given, and says where
/// The session's side of a scope check that elaborates nothing: each group's names are entered by its syntax alone ([`Scoped::declares`]). So
/// The session's side of the conversation.
/// the text's names lead ([`Scoper::walked`], [`Scoper::sought`]). Whoever runs it takes the rows out of the table again
/// Token text and spans, for a session naming the globals it creates.
/// What a function's signature says of unfolding (spec §4.14).
/// What came of offering a scoped group to the session ([`Admit::announce`]).
/// Whether `message` refuses a text for an operator whose fixity an `open` line of a `where` block did not bring, or for a name that an `open` line of a record may bring.
impl Admit for NamesOnly {
impl Clone for Scoped {
impl Drop for Clause {
impl Eq for UsedBehind {}
impl From<RowOpened> for FieldOpened {
impl ModuleId {
impl NamesOnly {
impl OpenedFrom {
impl OpenedHere {
impl PartialEq for UsedBehind {
impl PatternRead {
impl RecordDecl {
impl Sealing {
impl<'a> Toks<'a> {
pub enum Announced {
pub enum ClauseLhs {
pub enum OpenedFrom {
pub enum ScopedKind {
pub fn enter_unscoped(
pub struct Clause {
pub struct ConDecl {
pub struct DataDecl {
pub struct FieldLine {
pub struct FieldOpened {
pub struct ModuleId(pub u32);
pub struct NamesOnly {
pub struct OpenedHere {
pub struct OpenedName {
pub struct PatternRead {
pub struct RecordDecl {
pub struct Scoped {
pub struct Sealing {
pub struct Toks<'a> {
pub struct UsedBehind {
pub trait Admit {
pub type FieldsOpened = Vec<FieldOpened>;
pub(crate) fn left_unparsed(message: &crate::message::Message) -> bool {
pub(crate) struct LentAs<'s, 't> {
pub(crate) type RowOpened = (Option<GlobalId>, Option<Fixity>);
pub(super) const A_PRINTED_BLANK: &str = "is no hole: antt reads it as `_`, with its arguments and projections, as it reads what a goal prints. For a hole, write `?`, or `?name` with a name that is not all digits";
pub(super) type WithFixities<T> = Vec<(T, Option<Fixity>)>;
use super::*;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
