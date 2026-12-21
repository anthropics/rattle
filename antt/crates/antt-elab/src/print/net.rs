



























                        a_tactic |= matches!(g.ast.get(part), Tm::Tactic { .. });
                        g.ast.children(part, &mut todo);
                        row.public,
                        row.spelling.to_string(),
                        row.table.module.clone(),
                        row.table.taken_at.clone(),
                    "it is read as another tree than was built (written out as bytes, the two differ from byte {same} on, of {} and {})",
                    (
                    (c.where_).retain(|w| !matches!(w.kind, ScopedKind::Open { .. }));
                    (last.name, last.repeats) = (None, a_tactic);
                    )
                    .filter(|tok| given(tok))
                    .iter()
                    .map(|tok| (tk.text(*tok), k)),
                    .to_string(),
                    // (written again, the type stands under the names before it, which a tactic in it would reach)
                    is.len()
                    let (mut todo, mut a_tactic) = (vec![last.ty], false);
                    was.len(),
                    while let Some(part) = todo.pop().filter(|_| last.repeats) {
                    }
                "as it is printed the module does not export `{}` as it was built: under that name it has another item, another fixity, another `pub` or `unfoldable` mark, or nothing",
                "as it is printed the module does not pass the module `{}` on as it was built",
                "as it is printed the module exports `{}`, which it did not as it was built",
                "other modules may unfold `{}` as it was built and not as it is printed, or the other way round",
                "the tree that was built and the one that is read could not be compared: the stack ran out, or a variable has no binder"
                && (built.minted.iter()).any(|(tok, _)| Some(self.tk.text(*tok)) == first)
                && let mut call = call.clone()
                && let Tm::Tactic { tactic, own, .. } = &mut call
                ))
                .below()
                .collect()
                .filter(|_| matches!(g.kind, ScopedKind::Mutual(_)));
                .find(|(t, _)| *t == tok)
                .into_iter()
                .iter()
                .map(|(_, g)| *g);
                .map(|row| {
                .minted
                .next()
                // (for whoever looks into it, by [`crate::incr::key::GroupKey`]'s encoding)
                // (in a text each member says for itself whether it is private, and the block says nothing)
                _ => g,
                _ => {}
                all.extend(own.take().map(|set| (*tactic, g.ast.get(set).clone())));
                continue;
                continue;
                continue;
                differ.push((None, how));
                differ.push((Some(row.global), how));
                else_than(&format!(
                for c in clauses.iter_mut() {
                g.ast.replace(t, call);
                g.ast.replace(t, Tm::Dim(end));
                g.ast.replace(t, Tm::Times(components));
                Head::Derived(it) => it.passes = Passes::by(it.passes.steps().to_vec()),
                Head::Global(_, it) => *it = Passes::by(it.steps().to_vec()),
                if let Some(last) = components.last_mut() {
                Kind::NotRead,
                let end = if &*digits == "0" { Dim::Zero } else { Dim::One };
                let private = std::mem::take(&mut g.private);
                let same = was.iter().zip(&is).take_while(|(a, b)| a == b).count();
                members(k)
                members.iter_mut().for_each(|m| m.private |= private);
                ScopedKind::Mutual(members) => members.first().unwrap_or(g),
                shown(&row.spelling)
                shown(&row.spelling)
                shown(&row.spelling)
                shown(spelling)
                split_at_the_unnamed(&mut g.ast, t, binders, cod);
                todo.extend(clauses.iter_mut().flat_map(|c| &mut c.where_))
                todo.extend(clauses.iter_mut().flat_map(|c| &mut c.where_));
                todo.extend(members);
                }
                }
                })
            (&table.modules)
            (Some((was, _)), Some((is, _))) => {
            (Some(was), Some(is)) if was == is => None,
            )),
            );
            );
            );
            );
            );
            *there.entry(*a).or_insert(*b) == *b && *back.entry(*b).or_insert(*a) == *a
            .and_then(|k| self.built.get(k).copied());
            .checked_sub(1)
            .collect();
            .map(|(tok, ..)| id_of(toks.text(*tok)).map(|id| (*tok, id)))
            .read
            _ => continue,
            _ => Kind::Refused,
            _ => runs.push(vec![b]),
            _ => Some((
            _ => Vec::new(),
            _ => {}
            blocks: Default::default(),
            built,
            built.minted.iter().find(spelled).map(|(_, id)| *id)
            by_name,
            by_name.extend(
            by_name.extend(found_by[k].map(|by| (by, k)));
            continue;
            continue;
            differ.push((Some(row.global), how));
            differ.push((Some(row.global), how));
            f = g.ast.push(at, Tm::App(f, Arg::Explicit(*a)));
            fields: None,
            file,
            found_by,
            g.ast.replace(t, named);
            head => Tm::Head(head),
            Head::ProjOf { of, field } => Tm::Proj(of, field),
            how: how.into(),
            how: how.into(),
            id.unwrap_or(GlobalId(u32::MAX))
            id.unwrap_or(GlobalId(u32::MAX))
            ids.push(id);
            if !differ.iter().any(|(_, said)| *said == how) {
            if !differ.iter().any(|(of, _)| *of == Some(row.global)) {
            if let call @ Tm::Tactic { own: Some(_), .. } = g.ast.get(t)
            kind,
            kind,
            let built = net.built.get(net.read)?;
            let first = g
            let how = "it declares more or fewer names than were built";
            let how = "the print has a group that was not built";
            let how = "the scope checker does not come to it";
            let how = format!(
            let how = format!(
            let how = format!(
            let how = format!(
            let id = built
            let id = ids.get(names.len() - 1).copied().flatten();
            let lost = self.built[k];
            let may_be = net.found_by[net.read].is_none() && an_open.is_none_or(|it| it == open);
            let open = matches!(built.group.kind, ScopedKind::Open { .. });
            let spelled = |(tok, _): &&(TokIx, GlobalId)| self.tk.text(*tok) == text;
            let under = match &g.kind {
            let why = first.unwrap_or(g).ast.refused_for_a_form();
            match head {
            matches!(built.group.kind, ScopedKind::Mutual(_))
            may_be.then_some(net.read)
            name: of.name.to_string(),
            name: of.unwrap_or(THE_MODULE).to_string(),
            names.push(tok);
            NamesOnly::new(self.file).unscoped(toks, globals, file, group, names, err)
            None => self.fields = built.fields,
            None => self.in_whose_place(first, None),
            nth: None,
            nth: Some(of.nth),
            otherwise: Vec::new(),
            read.private = built.private;
            read: 0,
            return else_than("a call of a tactic is read without the set that it was built with");
            return else_than("it declares other names than were built");
            return else_than("it stands in other `mod _` blocks than it was built in");
            return NamesOnly::new(self.file).admit(toks, globals, group);
            return NamesOnly::new(self.file).admit(toks, globals, group);
            return NamesOnly::new(self.file).unscoped(toks, globals, file, group, names, err);
            return None;
            ScopedKind::Data(_) | ScopedKind::Record(_) | ScopedKind::Ruleset { .. } => {}
            ScopedKind::Function { clauses, .. } => {
            ScopedKind::Function { clauses, .. } => {
            ScopedKind::Mutual(members) => members.iter().filter_map(first_declared).collect(),
            ScopedKind::Mutual(members) => todo.extend(members),
            ScopedKind::Mutual(members) => {
            ScopedKind::Open { record, .. } => *record = None,
            ScopeErrorKind::ResourceLimit => Kind::NotRead,
            self.passes(self.built.len());
            self.says(built, how, Kind::SomethingElse);
            self.says(lost, how, Kind::Lost);
            self.says_of_none(first, how, kind);
            self.says_of_none(first, how, Kind::SomethingElse);
            Some((how, kind)) => self.says(built, how, kind),
            Some(run) if !unnamed(&b) && !run.iter().any(unnamed) => run.push(b),
            Some(same) => Some(same),
            stack,
            tk,
            Tm::Numeral(digits) if matches!(&*digits, "0" | "1") => {
            Tm::OpApp { op, args, .. } => (op, args),
            Tm::Pi(binders, cod) => {
            Tm::Times(mut components) => {
            todo.extend(was.iter().zip(is));
            under.modules.iter().map(|(id, ..)| *id).collect()
            why.map(|it| format!("{REFUSES_IT}{}", it.0.message.finding()))
            {
            |tk: Toks<'_>, g: &Scoped| crate::incr::key::GroupKey::likeness(tk, &name_of, g, stack);
            }
            }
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
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        // (a block's number is the builder's or the reader's own; which groups share a block is not)
        // (a host may build an operator's application with no place at all: that is its name)
        // (A name that the group declares is found by its number in the tree; by its text from outside. The value that an `open` line defines has a name
        // (a refused `mutual` block is told member by member: the later ones belong to the built group that the one told first has found)
        // (a text's call has its tactic's own set, whether or not the host gave it one)
        // (any names will do by which the same item has the same name in both)
        // (its names get the built ids where they are spelled alike, so that the groups that cite them are not read otherwise for its sake)
        // (Of two that are found by one name, the first. A `mutual` block is found by each member's first name too: if it is refused, the member at fault
        // (what a host builds has not been held to it, so the refusal may stand)
        // is told first.)
        // of the scope checker's making.)
        // the ids of what was built, in the order in which a group's names get theirs
        _globals: &mut GlobalTable,
        _toks: Toks<'_>,
        an_open: Option<bool>,
        built.group.declares(&mut |tok, _| {
        built: AsBuilt<'k>,
        built: Vec<AsBuilt<'k>>,
        cod = ast.push(at, Tm::Pi(run, cod));
        err: &ScopeError,
        even_out_the_terms(g);
        file: FileId,
        file: FileId,
        first.get_or_insert(tok);
        first: Option<&str>,
        for (spelling, ..) in lost.chain(new) {
        for a in before {
        for k in (0..built.len()).rev() {
        for k in self.read..upto {
        for t in (0..g.ast.len() as u32).map(TmRef) {
        found.dedup();
        g.ast.replace(t, Tm::App(f, Arg::Explicit(*last)));
        given.dedup();
        GlobalId(u32::MAX)
        globals: &mut GlobalTable,
        globals: &mut GlobalTable,
        group.declares(&mut |tok, _| {
        group: &Scoped,
        group: Option<TokIx>,
        ids.unwrap_or_else(|| {
        if !given.iter().all(|it| found.contains(it)) {
        if !read.names.named(&row.spelling).contains(row) {
        if !stopped {
        if built.declared_names().into_iter().all(generated) {
        if let (ScopedKind::Mutual(was), ScopedKind::Mutual(is)) = (&built.kind, &mut read.kind) {
        if let Tm::Head(head) | Tm::OpApp { op: head, .. } = t {
        if names.len() != ids.len() || ids.iter().any(Option::is_none) {
        if row.public && !built.names.named(&row.spelling).contains(row) {
        if was.len() != is.len() || !(an_open || was.iter().zip(&is).all(named_alike)) {
        if was.len() != is.len() || !was.iter().zip(&is).all(same_block) {
        let (mut given, mut found) = (without_own_sets(&mut was), without_own_sets(&mut read));
        let (mut was, mut read) = (comparable(built.group), comparable(read));
        let (op, args) = match g.ast.get(t).clone() {
        let (there, back) = (&mut self.blocks.0, &mut self.blocks.1);
        let (tk, stack) = (self.tk, self.stack);
        let (was, is) = (blocks_of(built.group), blocks_of(read));
        let (was, is) = (built.group.members(), read.members());
        let (was, is) = (rows(built), rows(read));
        let an_open = matches!(built.group.kind, ScopedKind::Open { .. });
        let an_open = matches!(group.kind, ScopedKind::Open { .. });
        let at = g.ast.span(t);
        let at = named.filter(|at| *at >= self.read).or_else(|| next(self))?;
        let blocks_of = |g: &Scoped| -> Vec<ModuleId> {
        let built = match last.filter(declares) {
        let declares = |built: &AsBuilt<'_>| {
        let else_than = |how: &str| Some((how.to_string(), Kind::SomethingElse));
        let first = first.filter(|_| !an_open);
        let first = first_declared(group).map(|tok| toks.text(tok));
        let first = group.map(|tok| toks.text(tok));
        let for_a_form = |g: &'_ Scoped| {
        let found_by: Vec<_> = built.iter().map(|built| found_by(tk, built)).collect();
        let generated = |tok: TokIx| matches!(tk.origin(tok), Origin::Generated { .. });
        let given = |tok: &TokIx| !matches!(tk.origin(*tok), Origin::Generated { .. });
        let how = format!("{REFUSES_IT}{}", err.message.finding());
        let id_of = |text: &str| {
        let ids: Option<Vec<_>> = (names.iter())
        let kind = match err.kind {
        let last = self
        let likeness =
        let line = r.field_opened.iter().flatten().next_back()?;
        let lost = was.iter().filter(|row| !is.contains(row));
        let members = |k: usize| match &built[k].group.kind {
        let mut by_name = Map::default();
        let mut f = g.ast.push(at, named);
        let mut ids = Vec::new();
        let mut names = Vec::new();
        let name_of = |g: GlobalId| -> std::sync::Arc<str> { g.0.to_string().into() };
        let named = first.and_then(|first| self.by_name.get(first).copied());
        let named = match op {
        let named_alike = |(a, b): (&TokIx, &TokIx)| generated(*a) || tk.text(*a) == toks.text(*b);
        let new = is.iter().filter(|row| row.2 && !was.contains(row));
        let next = |net: &Self| {
        let refused = for_a_form(group).filter(|_| for_a_form(built.group).is_none());
        let refused = refused.map(|how| (how, Kind::Refused));
        let rows = |table: &ModuleExports| -> Vec<(String, String, bool, crate::ast::Passes)> {
        let run = runs.pop().expect("more than one");
        let same_block = |(a, b): (&ModuleId, &ModuleId)| {
        let ScopedKind::Record(r) = &so_far.kind else {
        let Some((last, before)) = args.split_last() else {
        let Some(args) = args.into_iter().collect::<Option<Vec<_>>>() else {
        let Some(built) = built else {
        let Some(built) = self.in_whose_place(first, Some(an_open)) else {
        let t = TmRef(k);
        line.names.is_empty().then(Vec::new)
        mark_alike(&was, &mut read, &generated);
        match &mut g.kind {
        match &mut g.kind {
        match (likeness(tk, &was), likeness(toks, &read)) {
        match runs.last_mut() {
        match self.differs(built, toks, group).or(refused) {
        names: &[(TokIx, GlobalKind, Option<Span>)],
        Net {
        Ok(names.into_iter().zip(ids.into_iter().flatten()).collect())
        read: &Scoped,
        return;
        self.fields.take().cloned()
        self.otherwise
        self.otherwise.push(Listed {
        self.otherwise.push(Listed {
        self.passes(at);
        self.read = at + 1;
        self.read = self.read.max(upto);
        self.says(built, how, kind);
        so_far: &Scoped,
        Some(self.built[at])
        stack: antt_terms::StackBudget,
        tk: Toks<'k>,
        toks: Toks<'_>,
        toks: Toks<'_>,
        toks: Toks<'_>,
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } else if built.sealed.contains(&row.global) != read.sealed.contains(&row.global) {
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
        };
        };
        };
        };
        };
        };
        };
        };
        };
    (!respelled).then(|| tk.text(first))
    ) -> Net<'k> {
    ) -> Option<(String, Kind)> {
    ) -> Option<AsBuilt<'k>> {
    ) -> Option<FieldsOpened> {
    ) -> Result<Vec<(TokIx, GlobalId)>, ScopeError> {
    ) -> Vec<(TokIx, GlobalId)> {
    // (`Passes::by_way_of` is a shortcut to the same arguments, which a host may leave out)
    // (a loop, as wherever groups are gone through)
    // (a loop: groups nest as deep as a text likes)
    // the runs, each an unnamed domain or what stands between two of them
    /// [`AsBuilt::fields`] of the group read last, if it was read as it was built
    /// A print writes the projections. So the net takes the `*` of a record's `open` line to bring nothing, and refuses a name below it that is not in scope. Of a list it knows no fields.
    /// as something else, in silence
    /// comes after, and what stopped it is said of the whole.
    /// for each of them, the name by which it is found again in the reading ([`found_by`])
    /// how many of them the scope checker has come to or passed
    /// How the group `read` differs from `built`, in whose place it stands and whose ids its names have, if it does.
    /// its number among the groups that were kept of the module
    /// its number among the groups that were kept of the module, if it is one of them
    /// of an `open` line, the fields that the session found for its names
    /// that is known. It is the one that is found by that name, if it is still to come: the reading has then lost the ones before it. Else
    /// The built group `of` is read otherwise.
    /// The built group in whose place the scope checker has read a group that declares `first` first, or nothing. `an_open`: whether that is an `open` line, if
    /// the groups that are read otherwise than they were built
    /// the groups that the print holds, in its order
    /// the ids that the session gave its names
    /// the next one, if that is found by no name and may be it. `None`: the print holds a group that was not built.
    /// The reader has nothing in its place: it went past it, for what it made of another group, or ended before it. Whoever reads the print back misses it
    /// the reader refuses it: so whoever reads the print back hears of it
    /// The reading has gone past the built groups before number `upto` without coming to them.
    /// The reading has something under the name `of` that stands in no built group's place.
    /// The scope check is over: the groups that it never came to are read otherwise too. Not so if it `stopped` before the text's end: then nothing is known of what
    /// the table that their names are in
    /// this run's stack ran out in the reading, or a check of antt's own failed in it: nothing is known of the group
    /// what the session calls it
    /// what the session calls it, or what the reading does, or [`THE_MODULE`]
    /// which `module _` block of the reading each built one is, and the other way round
    /// which of them is found by each such name
    Admit, FieldsOpened, FileId, GlobalKind, GlobalTable, ModuleExports, ModuleId, NamesOnly,
    all
    ast.replace(t, Tm::Pi(runs.pop().expect("one is left"), cod));
    blocks: (Map<ModuleId, ModuleId>, Map<ModuleId, ModuleId>),
    built: &ModuleExports,
    built: Vec<AsBuilt<'k>>,
    by_name: Map<&'k str, usize>,
    clippy::disallowed_fields,
    counts: &dyn Fn(GlobalId) -> bool,
    differ
    even_out(&mut g);
    fields: Option<&'k FieldsOpened>,
    file: FileId,
    first
    fn admit(
    fn differs(
    fn fields_ahead(
    fn fields_of_the_open(&mut self) -> Option<FieldsOpened> {
    fn in_whose_place(
    fn passes(&mut self, upto: usize) {
    fn says(&mut self, of: AsBuilt<'k>, how: impl Into<String>, kind: Kind) {
    fn says_of_none(&mut self, of: Option<&str>, how: impl Into<String>, kind: Kind) {
    fn unscoped(
    for b in binders {
    for k in 0..g.ast.len() as u32 {
    for row in built.names.iter().filter(|row| counts(row.global)) {
    for row in read.names.iter().filter(|row| counts(row.global)) {
    for t in g.ast.terms_mut() {
    found_by: Vec<Option<&'k str>>,
    g
    g.opened.clear();
    group.declares(&mut |tok, _| {
    if binders.len() < 2 || !binders.iter().any(unnamed) {
    if modules {
    let (mut todo, mut all) = (vec![g], Vec::new());
    let at = ast.span(t);
    let first = first_declared(built.group)?;
    let made_up = matches!(built.group.kind, ScopedKind::Open { .. });
    let mut cod = cod;
    let mut differ = Vec::new();
    let mut first = None;
    let mut g = g.clone();
    let mut runs: Vec<Vec<Binder>> = Vec::new();
    let mut todo = vec![(built, read)];
    let mut todo = vec![g];
    let respelled = made_up || matches!(tk.origin(first), Origin::Generated { .. });
    let shown = crate::names::shown;
    let unnamed = |b: &Binder| b.name.is_none() && b.kind != BinderKind::Cof;
    Lost,
    modules: bool,
    NotRead,
    otherwise: Vec<Listed>,
    pub fields: Option<&'k FieldsOpened>,
    pub group: &'k Scoped,
    pub how: String,
    pub kind: Kind,
    pub minted: &'k [(TokIx, GlobalId)],
    pub name: &'k str,
    pub name: String,
    pub nth: Option<usize>,
    pub nth: usize,
    pub(crate) fn done(mut self, stopped: bool) -> Vec<Listed> {
    pub(crate) fn new(
    read: &ModuleExports,
    read: usize,
    reason = "for a display: both are tables of the module in hand, and nothing that is built or checked hangs on what a line of its print says"
    Refused,
    ScopeError, ScopeErrorKind, Scoped, ScopedKind, Toks,
    SomethingElse,
    stack: antt_terms::StackBudget,
    tk: Toks<'k>,
    while let Some((built, read)) = todo.pop() {
    while let Some(g) = todo.pop() {
    while let Some(g) = todo.pop() {
    while runs.len() > 1 {
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
#[derive(Clone, Copy)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[expect(
) -> Vec<(Option<GlobalId>, String)> {
)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! group that was built: the same tree, up to what hangs on who made its names and to the order of the constructors that share a name ([`crate::incr::key::GroupKey::likeness`]), and to a tactic's own set that only the reading has. What the model
//! misses is then seen, whatever it is: a name that a reader finds something else for, an application that is grouped otherwise, a line
//! that layout takes for something else.
//! The module's table is held too: what the reading exports against what was built ([`tables_differ`]). docs/printing-what-was-built.md, section 3, says what the net does not see.
//! The net under the print of a built module. The printer spells names by a model of the scope checker ([`super`]), and a model can fall short. So
//! when a module's print is written, antt's own scope checker reads it, elaborating nothing, and each group that it reads is held against the
/// [`even_out`], of `g`'s own arena.
/// `g` as two readings are compared ([`even_out`]).
/// A group that is read otherwise than it was built.
/// A group that the print holds, as it was built.
/// above the group bring goes: it only decides how the group is displayed. So do the `open` lines of `where` blocks, which the print leaves out, and the record that a host names for an opened value, which no text names. Each application of an operator becomes the application of its
/// generated, the group of `read` in its place gets its mark.
/// How the table of a module as its print is read, `read`, differs from the table of the module as it was built: each difference with the item whose row it is, if it is an item's. Both are
/// In a text an unnamed domain is a Π of its own, `(x : A) → B → C`. A host can build one Π over several binders with such a domain among them: it becomes the Πs
/// In what way a group is read otherwise than it was built.
/// is how a text's are read; the elaborator makes the numeral of them again where a number is wanted. What a host says of a whole `mutual` block, that it is
/// name, which the print writes where the operator's form is not in force. One Π over several binders is split at each
/// print chose for itself, and for a declaration under a generated name, which the print has to spell. Those are private, so only the module itself and the modules below it
/// print may have respelled it (a generated name), or the scope checker makes it up (the value that an `open` line defines).
/// private, is said of each member.
/// see them; a row more that is `pub` is a difference. `counts`: whether an item's rows are held at all. `modules`: whether the rows that denote modules are.
/// Takes out of `g` what two readings of one text, or a built tree and its print's reading, may differ in and mean the same by. The list of what `open` lines
/// Takes the tactics' own sets off the calls in `g`, and gives each tactic with the set that it had.
/// that the text gives.
/// The first name that `group` declares, in the order in which a group's names get their ids.
/// The name by which a built group is found again in the reading: the first that it declares, in the order in which a group's names get their ids, unless the
/// The print marks no function under a generated name `pub`, since no module's table has it: so where every name that a group of `built` declares is
/// The session's side of the scope check of a print ([`Admit`]). It elaborates nothing. Each group that the scope checker reads gets the ids of the group that
/// unnamed domain, and a product's last component loses its name and, unless the type that it shares calls a tactic, gets a type of its own, as a text has them. The numerals `0` and `1` become the ends of a dimension, which
/// was built in its place, so that the module's own items are the same items in both readings, and is held against that group.
/// What stands before the scope checker's own words, where it refuses something.
/// What stands in [`super::Printed::read_otherwise`] for the name of a group where the whole text is meant.
/// whether it is `pub`, whether it gives the right to unfold; and an item of the module's own is sealed in both or in neither. The reading has rows more: for the `use` lines that the
/// whole tables ([`ModuleExports::whole`]), and the module's own items have the same ids in both ([`Net`]). Every row that was built is read, with its marks: its spelling, its fixity,
fn even_out(g: &mut Scoped) {
fn even_out_the_terms(g: &mut Scoped) {
fn first_declared(group: &Scoped) -> Option<TokIx> {
fn found_by<'k>(tk: Toks<'k>, built: &AsBuilt<'k>) -> Option<&'k str> {
fn mark_alike(built: &Scoped, read: &mut Scoped, generated: &dyn Fn(TokIx) -> bool) {
fn split_at_the_unnamed(ast: &mut Ast, t: TmRef, binders: Vec<Binder>, cod: TmRef) {
fn without_own_sets(g: &mut Scoped) -> Vec<(GlobalId, Tm)> {
impl Admit for Net<'_> {
impl<'k> Net<'k> {
pub(crate) const REFUSES_IT: &str = "the scope checker refuses it: ";
pub(crate) const THE_MODULE: &str = "(module)";
pub(crate) enum Kind {
pub(crate) fn comparable(g: &Scoped) -> Scoped {
pub(crate) fn tables_differ(
pub(crate) struct AsBuilt<'k> {
pub(crate) struct Listed {
pub(crate) struct Net<'k> {
use crate::ast::{Arg, Ast, Binder, BinderKind, Dim, GlobalId, Head, Passes, Tm, TmRef};
use crate::hash::Map;
use crate::names::Origin;
use crate::scope::{
use crate::span::Span;
use crate::token::TokIx;
}
}
}
}
}
}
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
