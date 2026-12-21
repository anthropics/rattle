// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Where a dotted name begins, and the way down from there: one walk over the graph of names (docs/elaborator/s3-scope-and-resolution.md, §3.5).
//!
//! Names form one graph. At the top stand the libraries and `Prim`; under a library its modules; under a module its items; under a data
//! type or a record its members. A `use` leaf adds one edge, from the module that writes it to what it names.
//! A place sees frames, nearest first: binders; the file's own blocks around it; the module's top level with what its header brings;
//! `Prim` and its `pub` names; the libraries. Before a dot a name means the nearest binding of its spelling, as anywhere else, and each further
//! name follows the edge of that name out of the node reached. From what has no members no edge leads: in a term the further names are
//! projections from it, be it the first name's binding or a definition at the end of a path, and elsewhere the name is an error.
//!
//! This file holds the way as far as it leads through modules, and the first step where it begins at a type. What a module's table or a type
//! has under the last names is read by [`Scoper::module_member`] and [`Scoper::dotted_member`].

use super::*;

/// A node that has members.
enum At {
    /// a module, by its whole name. Of a module that only leads on to one that the place's context holds, no table is at hand
    Module {
        name: String,
        table: Option<Arc<ModuleExports>>,
    },
    /// a record or a data type
    Type(GlobalId),
}

/// What the first name of a dotted name means ([`Scoper::head`]).
enum Head {
    /// a node that has members, and whether it stands at the roots, so that the names are a module's whole path
    At(At, bool),
    /// the library that is mounted at the path which so many names spell ([`crate::project::Mount`])
    Mounted(String, usize),
    /// two nodes under one name: an item that has members, and the module that a `use` line brings under the item's spelling, with its table.
    /// The next name is looked for among the item's members first ([`Scoper::path_begins`])
    Shared(GlobalId, Arc<ModuleExports>),
    /// something that has no members, or several things that `use` lines or the prelude bring, which the first name's own reading refuses:
    /// what it is, in words
    NoMembers(&'static str),
    /// nothing, or several things of the file's own, of which none can be chosen
    Nothing,
}

/// What the tree of modules says of the next name at a module that the walk has reached ([`Scoper::by_the_tree`]).
pub(super) enum ByTheTree {
    /// the module has a child of that name, which this file may name
    AChild,
    /// it has one, which this file may not name: why not
    Barred(WhyNot),
    /// it has none
    NoChild,
    /// its `mod` lines have not been read
    NotRead,
}

/// A step of the walk down a dotted name ([`Scoper::module_below`]).
enum Step {
    /// to a module: its whole name, and its table if that is at hand
    To(String, Option<Arc<ModuleExports>>),
    /// nowhere, and what is left of the name is not for the table either: the next name is a child that this file may not name, or the module's `mod` lines have not been read, or
    /// [`Scoper::sees_one_of_two`] holds
    Short,
    /// the next name is no module's: what is left of the name is for the table of the module reached
    NoModule,
}

/// A dotted name as the walk reads it ([`Scoper::dotted`]).
#[derive(Clone, Copy)]
pub(super) struct Dotted<'x> {
    /// it is written behind the keyword `package`: its first name is read among the libraries and `Prim` alone, whatever the text binds
    pub(super) rooted: bool,
    /// its names as they are spelled, joined by dots. The keyword is none of them
    pub(super) names: &'x str,
}

impl<'x> Dotted<'x> {
    /// `names` with no keyword before them.
    pub(super) fn plain(names: &'x str) -> Dotted<'x> {
        let rooted = false;
        Dotted { rooted, names }
    }

    /// The name at token `t` of `toks`, dotted or not. Here the lexer is asked what a dotted name begins with
    /// ([`crate::token::segments`]). Past this nothing looks for the keyword in a spelling, where `«package».x` and `package.x` are alike.
    pub(super) fn at(src: &'x str, toks: &'x Tokens, t: TokIx) -> Dotted<'x> {
        let names = toks.text(src, t);
        // (only the lexer makes a dotted token, so one stands in the text)
        let first = (toks.kind(t) == TokKind::QName)
            .then(|| crate::token::segments(src, toks.span(t)).next())
            .flatten();
        match first {
            Some(first) if first.kind == TokKind::Rw(crate::token::Rw::Package) => Dotted {
                rooted: true,
                names: &names[first.text.len() + 1..],
            },
            _ => Dotted::plain(names),
        }
    }
}

/// The name as a message states it, so that it reads back: the keyword as it is, and each name escaped where it must be.
impl std::fmt::Display for Dotted<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self.rooted {
            true => f.write_str(&crate::names::written_behind_package(self.names)),
            false => f.write_str(&crate::names::shown(self.names)),
        }
    }
}

/// What a dotted name begins with ([`Scoper::path_begins`]).
pub(super) enum Begins<'x> {
    /// modules: the table of the last of them, as this file sees it, and what is left of the name
    Modules(Arc<ModuleExports>, &'x str),
    /// modules, of which one is not to be had: the whole name of the module at which the walk stopped, and what is left of the name. That module's table is not at hand, or the next name is a
    /// child of it that this file may not name ([`Scoper::not_had`])
    NotHad(String, &'x str),
    /// a record or a data type: that, its name as written, and what is left of the name
    Type(GlobalId, &'x str, &'x str),
    /// a path that leads to the file's own module: what is left of the name ([`Scoper::own_member`])
    Own(&'x str),
    Nothing,
}

use antt_text::show::first_name;

impl<'a, 't> Scoper<'a, 't> {
    /// [`Dotted::at`] of this text's token `t`.
    pub(super) fn dotted(&self, t: TokIx) -> Dotted<'a> {
        Dotted::at(self.src, self.toks, t)
    }

    /// The table of the module `name`, a whole name, as this file sees it, if the place's context holds the module: a line of the header names
    /// it, the loader fetched it for a path of the text ([`Self::with_mentioned`]), or it is `Prim.Axiom`, `Prim.Derive` or `Prim.Cof`. Or why the loader could not fetch it. A term that a
    /// front end hands over has only what its lines name, and the last two, which antt's prints name.
    pub(super) fn held(&self, name: &str) -> Option<Result<&Arc<ModuleExports>, &WhyNot>> {
        let unmarked = Unmarked::of(name);
        let name = unmarked.characters();
        if let Some(table) = self.taken_from.get(&unmarked) {
            return Some(Ok(table));
        }
        // (`Prim`, or a library's root that no line has applied)
        let plain = |t: &&Arc<ModuleExports>| t.module == name && t.taken_at.is_empty();
        if let Some(table) =
            (self.frames.lines()).find_map(|it| it.qualifiers.get(&unmarked).filter(plain))
        {
            return Some(Ok(table));
        }
        // (these go with the build, so the loader has nothing to fetch or to note for them)
        let fetched = |all: &[String]| {
            name == crate::session::AXIOM_MODULE_NAME
                || all.binary_search_by(|m| (**m).cmp(name)).is_ok()
        };
        let printed = [
            crate::session::DERIVE_MODULE_NAME,
            crate::session::COF_MODULE_NAME,
        ];
        (printed.contains(&name) || fetched(self.mentioned.as_ref()?))
            .then(|| Some(self.available.get(name)?.as_ref()))?
    }

    /// Whether `name`, a module's whole name, is that of the file's own module, in a text whose own path is read: a file's. (A term that a front end hands
    /// over names only the modules that its import lines name.)
    pub(super) fn is_the_own_module(&self, name: &str) -> bool {
        self.mentioned.is_some() && self.module_name.as_deref() == Some(name)
    }

    /// Whether the module `name`, a plain whole name, leads on to a module that the place's context holds: the loader was asked for a module below it, or a line names one. So do the file's
    /// own module, and each module above it.
    pub(super) fn leads_on(&self, name: &str) -> bool {
        let below = |m: &str| m.strip_prefix(name).is_some_and(|r| r.starts_with('.'));
        let own = || (self.module_name.as_deref()).filter(|_| self.mentioned.is_some());
        let first_below = |all: &Vec<String>| {
            let before = |m: &String| m.bytes().lt(name.bytes().chain(*b"."));
            all.get(all.partition_point(before))
                .is_some_and(|m| below(m))
        };
        self.mentioned.iter().any(first_below)
            || own().is_some_and(|m| m == name || below(m))
            || self.taken_from.any(|path, _| below(path))
    }

    /// The module `name` at the roots as a node, if its table is at hand or it leads on ([`Self::leads_on`]), then with no table. It is asked for.
    fn module_at(&self, name: String) -> Option<At> {
        let name = Unmarked::of(&name).to_string();
        self.asked.asks_for(&name);
        let table = match self.held(&name) {
            Some(Ok(table)) => Some(Arc::clone(table)),
            // (one that could not be fetched may still lead on to one that was)
            _ if self.leads_on(&name) => None,
            _ => return None,
        };
        Some(At::Module { name, table })
    }

    /// Notes that a walk ended at `module`, reached by `route`, with no table, if another check could read on: the loader's reason is one to which no file is held ([`WhyNot::a_file_is_held_to_it`]), its native extension is not enabled, or its library is not at hand.
    /// Not for a host's term, which reaches only what its lines name, nor in a probe, on which no result rests.
    fn finds_nothing_at(&self, module: &str, route: &str) {
        if self.mentioned.is_none() || self.in_a_probe {
            return;
        }
        for path in [module, route] {
            if let Some(Err(why)) = self.held(path)
                && !why.a_file_is_held_to_it()
            {
                return self.asked.cannot_use(module, why);
            }
        }
        if module.starts_with(crate::session::NATIVE_MODULE_PREFIX) {
            let unknown = WhyNot::whole("no native extension of that name is enabled");
            if let Err(why) = self.held(module).unwrap_or(Err(&unknown)) {
                self.asked.cannot_use(module, why);
            }
        }
        if self.plugins.lack(module) {
            self.asked.finds_nothing_under(module);
        }
    }

    /// The module `name`, a plain whole name, which is a module by the tree: it is asked for, so that the loader fetches it, and its table is given if that is at hand. `route`: the way by which
    /// the walk has come there, from a library's name on. Behind a row the loader has the module under that.
    fn child_at(&self, name: String, route: &str) -> (String, Option<Arc<ModuleExports>>) {
        // (a child at which a library is mounted is that library's root, as behind a row)
        let mounted = self.mounted_as(&name).map(|(_, library)| library.clone());
        if mounted.is_some() {
            self.asked.goes_through_a_row();
        }
        let name = mounted.unwrap_or(name);
        self.asked.asks_for(&name);
        let by = |path: &str| self.held(path)?.ok().filter(|t| t.module == name);
        // (for a print that is read back nothing is fetched: the table may lie under another way to the module)
        let elsewhere = || {
            let mut all = self.read_once.then(|| self.available.sorted())?;
            all.find_map(|(_, it)| it.as_ref().ok().filter(|t| t.module == name))
        };
        let table = (by(route).or_else(|| by(&name)).or_else(elsewhere)).map(Arc::clone);
        (name, table)
    }

    /// Whether the module `module` has a child `name`. Of the file's own module its header tells, and of any other the `mod` lines that the session has read
    /// ([`Self::with_mod_lines`]). A text with no tree has the modules that its lines state, and so has every text below `Prim`: there a module has a child if such a module is among those, or
    /// leads on to one. `whole`: the way began at the roots. From a name that the header brings, no way leads down in a term that a front end hands over.
    pub(super) fn by_the_tree(&self, module: &str, name: &str, whole: bool) -> ByTheTree {
        if self.is_the_own_module(module) {
            return match self.own_child_named(name) {
                Some(_) => ByTheTree::AChild,
                None => ByTheTree::NoChild,
            };
        }
        // (where the file itself stands is known by its name, whoever has read the lines above it)
        let below = format!("{module}.{name}");
        if self.sees_the_whole_of(&below) {
            return ByTheTree::AChild;
        }
        let built_in = module.split('.').next() == Some(crate::session::PRIM_MODULE_NAME);
        if let Some(lines) = self.mod_lines.as_ref().filter(|_| !built_in) {
            let here = self.module_name.as_deref().unwrap_or_default();
            match lines.child(module, name, here) {
                None if self.read_once => {}
                None => return ByTheTree::NotRead,
                Some(Ok(Some(_))) => return ByTheTree::AChild,
                Some(Ok(None)) => return ByTheTree::NoChild,
                Some(Err(why)) => return ByTheTree::Barred(why),
            }
        }
        // (A term that a front end hands over reaches the built-in module that a line of its scope names: no name for the module comes with a leaf that brings an item of it.)
        let goes_down = whole || built_in || self.mentioned.is_some();
        if !goes_down {
            return ByTheTree::NoChild;
        }
        match self.held(&below) {
            Some(Ok(_)) => ByTheTree::AChild,
            // (one that could not be fetched may still lead on to one that was)
            _ if self.leads_on(&below) => ByTheTree::AChild,
            Some(Err(why)) => ByTheTree::Barred(why.clone()),
            None => ByTheTree::NoChild,
        }
    }

    /// The whole name of the child `name` of the text's own module, if it has one: by a `mod` line, or given ([`Scoper::with_given_children`]). Only in a text whose own path is
    /// read, a file's.
    pub(super) fn own_child_named(&self, name: &str) -> Option<String> {
        let own = (self.module_name.as_deref()).filter(|_| self.mentioned.is_some())?;
        let name = Unmarked::of(name);
        (self.declared_children().any(|c| c == name) || self.is_a_given_child(&name))
            .then(|| format!("{own}.{name}"))
    }

    /// Whether `name` is a given child. The answer is noted for the checked file, if the text is a plug-in's or has such children.
    pub(super) fn is_a_given_child(&self, name: &Unmarked<'_>) -> bool {
        let is_one = self.given_children.contains(name);
        if !self.given_children.is_empty() || self.is_a_plugins() {
            let asked = AskedOutside::Given(name.characters().to_string(), is_one);
            self.asked_outside.borrow_mut().insert(asked);
        }
        is_one
    }

    /// Whether a given child takes the name of a row that is to be made. A yes is noted. (After a no the row is in the checked file, which goes when a child takes its name.)
    pub(super) fn some_given_child(&self, takes_it: impl Fn(&Unmarked<'_>) -> bool) -> bool {
        let child = self.given_children.iter().find(|child| takes_it(child));
        child.is_some_and(|child| self.is_a_given_child(child))
    }

    /// A line brings `name`. Below the header or in a named block that makes no such row, so a no is noted too.
    pub(super) fn a_line_brings(&self, name: &Unmarked<'_>) {
        if self.mentioned.is_some() && (self.header_told || self.in_a_named_block()) {
            self.is_a_given_child(name);
        }
    }

    /// What the innermost of the file's own blocks that bind `name` binds it to, if that has members: a record or a data type.
    fn own_with_members(&self, name: &str) -> Option<GlobalId> {
        match self.lookup_blocks(name) {
            Some(Visible::Global(r)) if self.globals.looks().is_namespace(r) => Some(r),
            _ => None,
        }
    }

    /// Whether there is such a thing ([`Self::own_with_members`]): it hides a module's path that begins like it.
    pub(super) fn has_members_here(&self, name: &str) -> bool {
        self.own_with_members(name).is_some()
    }

    /// Whether the name that `item` of an `open` would bind means something here already ([`crate::session::entry::GuestScope::opened_outermost`]). It goes by what the
    /// host has stated, and by what the leaves found when they were read.
    pub(crate) fn is_spoken_for(&self, item: &crate::session::entry::GuestItem) -> bool {
        let crate::session::entry::Brings::Item { path, rename } = &item.brought;
        (rename.as_ref().or(path.last())).is_some_and(|name| self.spoken_for(name))
    }

    pub(crate) fn spoken_for(&self, name: &crate::names::Name) -> bool {
        let name = name.canonical();
        // (an operator's part is read as no name: so it would hide what is so spelled)
        let parts = crate::elab::parts_of(name);
        std::iter::once(name)
            .chain(parts)
            .any(|word| self.means_something(word))
    }

    pub(super) fn means_something(&self, name: &str) -> bool {
        self.lookup_frames(name).is_some()
            || self.ops_at(usize::MAX).is_part(name)
            || self.lookup_local(name).is_some()
            || self.frames.qualifier(name).is_some()
            || self.held(name).is_some()
            || self.leads_on(Unmarked::of(name).characters())
            || self.mounts.lie_below(Unmarked::of(name).characters())
            || self.mounts.whole(name).is_some()
            || self.is_lent_alone(name)
            || (self
                .names_alone
                .iter()
                .filter(|it| self.the_host_refuses(it)))
            .any(|it| crate::elab::parts_of(it).any(|part| part == name))
    }

    /// Whether a host lends names behind `name` alone ([`crate::session::entry::LentPath::behind`]), or refuses `name`. It hides what the header and the prelude bring.
    pub(crate) fn is_lent_alone(&self, name: &str) -> bool {
        self.names_alone.iter().any(|alone| alone == name)
    }

    /// What a dotted name begins at: the nearest binding of its first name, whatever that is. `rooted`: it is written behind `package` ([`Dotted::rooted`]).
    /// A binding that has no members hides what stands further out, as it does for a bare name. Such a binding is a
    /// binder, a `where`-bound function, an opened field, a constructor or a plain definition, of the file's, of a `use` line's or of the
    /// prelude's. So under a variable `r` the name `r.f` is never a path. ([`Scoper::refuse_behind_a_name_that_is_being_declared`] sees to a name that is being declared, which stands
    /// in no frame yet.)
    ///
    /// `past`: for the words of a refusal alone. What has no members is passed over, so that the refusal can say what it hides.
    fn head(&self, rooted: bool, names: &[&str], past: bool) -> Head {
        let first = names[0];
        let with_members = |g: GlobalId| self.globals.looks().is_namespace(g);
        let prim = crate::session::PRIM_MODULE_NAME;
        let module = |t: &Arc<ModuleExports>| At::Module {
            name: t.module.clone(),
            table: Some(Arc::clone(t)),
        };
        // (In a term that a front end hands over it leads only where a whole path leads there, into the modules that the term's lines name.)
        if rooted {
            let at = match first == prim {
                true => self
                    .header()
                    .qualifiers
                    .get(&Unmarked::of(prim))
                    .map(module),
                false => return self.at_the_roots(names, false),
            };
            return at.map_or(Head::Nothing, |at| Head::At(at, true));
        }
        // a binder; then what the innermost of the file's own blocks that bind the name binds it to
        if self.lookup_local(first).is_some() && !past {
            return Head::NoMembers("a local variable");
        }
        if let Some((block, beside)) = self.block_named(first) {
            match (self.table_of_a_block(block, &names[1..], false), beside) {
                (Some(table), Some(item)) => return Head::Shared(item, table),
                (Some(table), None) if names.len() > 1 => return Head::At(module(&table), false),
                (None, Some(item)) if names.len() == 2 && self.has_member(item, names[1]) => {
                    return Head::At(At::Type(item), false);
                }
                (None, _) if names.len() > 1 => return Head::Nothing,
                _ => {}
            }
        }
        // (A child of this module comes before what the module's table has under that spelling, as at any later step: [`Self::module_below`]. So before a declaration of the module's own. What
        // is no name of the module hides the child: a nearer block's name, and one that an `open` line brings.)
        let child = (self.own_child_named(first)).filter(|_| !self.frames.a_table_has(first));
        let gives_way = child.is_some() && self.frames.nearest_is_of_the_module(first);
        const OPENED: &str = "a field that an `open` line brings";
        let mut by_a_star = false;
        match self.lookup_blocks(first).filter(|_| !gives_way) {
            Some(Visible::Global(r)) if with_members(r) => return Head::At(At::Type(r), false),
            Some(_) if past => {}
            // (It yields to a path. So the walk is that of a reading which elaborates nothing, and does not know the name.)
            Some(Visible::Opened(k)) if self.opened[k as usize].came_by_a_star(self.toks) => {
                by_a_star = true;
            }
            Some(Visible::Opened(k)) if self.opened[k as usize].untyped => {
                return Head::NoMembers("a name whose line was refused");
            }
            Some(Visible::Opened(_)) => return Head::NoMembers(OPENED),
            Some(Visible::Where(_)) => return Head::NoMembers("a `where`-bound function"),
            Some(Visible::Global(g))
                if !matches!(self.globals.get(g).kind, GlobalKind::Con { .. }) =>
            {
                return Head::NoMembers("a definition of this file");
            }
            Some(Visible::Global(_) | Visible::Cons(_)) => {
                return Head::NoMembers("a constructor of this file");
            }
            Some(Visible::Ambiguous(_)) => return Head::Nothing,
            None if self.is_lent_alone(first) => return Head::Nothing,
            None => {}
        }
        // a child of this module: its `mod` line puts it in the module's scope. (The one name is not the child's whole path, so it does not stand at the roots.)
        if let Some(child) = child {
            // (a line of a named block may bring a type under its name)
            if let (Some(item), [_, member]) = (self.type_named(first), names)
                && (self.frames.means(first)).is_some_and(|it| !it.own && it.at > HEADER)
                && self.has_member(item, member)
            {
                return Head::At(At::Type(item), false);
            }
            // (a line of the header may bring the child itself under its name: then it is at hand with the header, and is not asked for)
            let brought = self.frames.qualifier(first);
            let is = (self.mounted_as(&child)).map_or(&child, |(_, library)| library);
            return match brought.filter(|t| t.module == *is) {
                Some(t) => Head::At(module(t), false),
                None => {
                    let (name, table) = self.child_at(child.clone(), &child);
                    Head::At(At::Module { name, table }, false)
                }
            };
        }
        // what the header brings
        self.uses_the_spelling(first);
        // (A module comes before an item of its spelling that has no members. `Prim` by itself comes with the prelude, further out.)
        let brought = self.frames.qualifier(first).filter(|_| first != prim);
        match (brought, brought.and_then(|_| self.shared(first))) {
            (Some(t), Some(item)) => return Head::Shared(item, Arc::clone(t)),
            (Some(t), None) if names.len() > 1 => return Head::At(module(t), false),
            _ => {}
        }
        let brings = |it: &(_, &Frame<'_>)| it.1.lines.imports.denotes(first).is_some();
        let at = self.frames.outward().find(brings).map_or(HEADER, |it| it.0);
        let imports = &self.frames[at].lines.imports;
        let came = |how: Came| -> Vec<GlobalId> {
            (imports.members(first).filter(|m| m.came == how))
                .map(|m| m.global)
                .collect()
        };
        // (Whatever a line brings under the first name decides how the whole name is read, also where it only stands in a path's way: so the
        // line is used, [`Scoper::unused_leaves`]. A walk for the words of a refusal marks it too. That costs a warning at most, in a text that is refused anyway.)
        self.uses.items.borrow_mut().extend(came(Came::Asked));
        match came(Came::Asked).as_slice() {
            [] => {}
            [g] if with_members(*g) => return Head::At(At::Type(*g), false),
            _ if !past => return Head::NoMembers("a name that a `use` line brings"),
            _ => {}
        }
        // the prelude
        match came(Came::Unasked).as_slice() {
            [] => {}
            [g] if with_members(*g) => return Head::At(At::Type(*g), false),
            _ if !past => return Head::NoMembers("a name of the prelude's"),
            _ => {}
        }
        if let Some(t) =
            (self.header().qualifiers.get(&Unmarked::of(prim))).filter(|_| first == prim)
        {
            return Head::At(module(t), false);
        }
        // (its line was refused, or waits for its module)
        if self.frames.a_table_has(first) && !past {
            return Head::Nothing;
        }
        // the roots: a library
        match self.at_the_roots(names, by_a_star) {
            Head::Nothing if by_a_star => Head::NoMembers(OPENED),
            head => head,
        }
    }

    /// [`Self::head`], where the first name is a library's or begins the path of a mount.
    fn at_the_roots(&self, names: &[&str], by_a_star: bool) -> Head {
        let before_the_last = names[..names.len() - 1].join(".");
        match self.by_the_mounts(&before_the_last) {
            Some((whole, names)) => Head::Mounted(first_name(&whole).to_string(), names),
            None if self.mounts.hide(names[0]) => Head::Nothing,
            None => match self.module_at(names[0].to_string()) {
                Some(at) => Head::At(at, true),
                None => {
                    let first = Unmarked::of(names[0]);
