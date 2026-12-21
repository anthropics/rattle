










































                    (Ok(holder), [name]) if !path.may_pass => Some((holder, name.to_string())),
                    _ => None,
                    by.push((name.clone(), local.clone()));
                    by.push((name.clone(), row.clone()));
                    let by = self.lines.leaves.entry(of.clone()).or_default();
                    let by = self.lines.modules.entry(module.clone()).or_default();
                    || !self.tree.stack.exhausted() && self.unfolds(below, name, resolve))
                && !(path.syntax || path.for_a_term || found.all || found.denotes.is_some())
                && ((self.declared(below, resolve)).is_some_and(|all| all.contains(name))
                && let [false, shows] = may_show_a_line(&text.src)
                && resolve.children_given(name).is_none()
                (brought.globs).extend(found.denotes.filter(below).map(|it| (it, path.public)));
                (brought.unfoldable).insert(a_glob.unwrap_or(&path.local).clone());
                (lines.globs.get(&it.0).into_iter().flatten()).map(|holder| (holder, &it.1));
                (self.lines.globs.entry(below.clone()).or_default()).push(name.clone());
                (self.tree.show_no_row, self.tree.asks_for_all_rows) = (known, false);
                *brought = Some(self.follow(holder, resolve));
                // (a glob takes a module below its own)
                Arc::make_mut(&mut holder.modules).remove(&path.local);
                break;
                brought.leaves.push((path.local.clone(), path.public, of));
                continue;
                globbed.entry(name).or_default().push(glob.clone());
                holder.shows = shows;
                if let (Some(module), true) = of {
                if let Some(of) = of.as_ref().filter(|_| all || *public) {
                let (module, item) = of.as_ref()?;
                let a_glob = found.denotes.as_ref().filter(|_| path.local.is_empty());
                let behind: Vec<&str> = path.whole.split('.').skip(found.names).collect();
                let below = |it: &String| it.starts_with(&format!("{module}."));
                let holder = Arc::clone(&self.reader.lines.holders[&it.0]);
                let known = std::mem::take(&mut self.tree.show_no_row);
                let of = match (found.module, &behind[..]) {
                let row = self.reader.row(&holder, &it.1, &mut self.resolve);
                meant.extend(self.meant((below, name), "", false, resolve)?);
                meant.extend(self.meant((module, item), holder, true, resolve)?);
                read = self.walk(&library, resolve, (true, &mut |_| {}));
                return Some(holder);
                self.rows.insert(it.clone(), row);
                self.tree.asks_for_all_rows = true;
                self.tree.declared_in(module, resolve)?,
                self.tree.keep_no_rows();
                self.tree.knows_of_no_line(name);
                self.tree.show_no_row.extend((!shows).then(|| name.clone()));
                }
                }
                };
            (Some([(module, item)]), _) if *module != holder.name => (module, Some(item)),
            (Some([]), Some((Some(module), true))) => (module, None),
            )))
            ..Brought::default()
            .is_none_or(|through| through.iter().any(|it| it == first_name(module)));
            _ => Brought::default(),
            _ => return None,
            above.extend((name.match_indices('.')).map(|(dot, _)| name[..dot].to_string()));
            alone: header.alone || !header.of_a_text,
            brought.unfoldable.contains(below)
            brought: Map::default(),
            covered = true;
            declared: Map::default(),
            each(&text);
            false => self.declared(holder, resolve)?.contains(name),
            false if brought.alone => false,
            for (below, _) in &brought.globs {
            for (below, _) in globs.filter(|glob| all || glob.1) {
            for (local, public, of) in &brought.leaves {
            for (row, of) in holder.modules.sorted() {
            for name in names {
            gives_its_levels: false,
            globbed: Map::default(),
            holder.modules = modules.unwrap_or_default();
            holder: holder.name.clone(),
            hosts: hosts.to_vec(),
            if !all
            if !holder.shows {
            if !self.rows.contains_key(it) {
            if all || *public {
            if brought.is_none() && (holder.shows || above.contains(&holder.name)) {
            if path.may_pass {
            if path.public && path.unfoldable {
            if path.whole.ends_with(".*") && path.local.is_empty() {
            if self.tree.met_a_circle {
            if self.tree.stack.exhausted() {
            item: item.cloned(),
            let (name, brought) = (&holder.name, brought.unwrap_or_default());
            let all = !self.tree.has_no_child(name) || brought.leaves.iter().any(from_within);
            let brought = all.then(|| self.follow(&mut holder, resolve));
            let declared = self.declared(&glob.0, resolve);
            let from_within = |leaf: &(_, _, Option<Held>)| leaf.2.iter().any(|of| of.0 == *name);
            let globbed = self.globbed(holder, resolve);
            let globs =
            let globs = globbed.get(name).into_iter().flatten();
            let leaves = leaves.map(|(holder, name)| (holder, name));
            let leaves = lines.leaves.get(&it).into_iter().flatten();
            let modules = self.tree.rows_of(name, resolve).ok().flatten();
            let mut names = self.names_shown(&glob.0, resolve);
            let mut names = self.names_shown(&holder.name, resolve);
            let mut read = self.followed(walked, resolve);
            let next = leaves.chain(globs).filter(|(holder, _)| counts(holder));
            let next = next.map(|(holder, name)| (holder.clone(), name.clone()));
            let rows = lines.modules.get(module).into_iter().flatten();
            lines: Lines::default(),
            meant: Map::default(),
            module: module.clone(),
            modules: Rows::default(),
            name,
            names.dedup();
            names.extend(declared.iter().flat_map(|all| all.sorted()).cloned());
            names.extend(holder.modules.sorted().map(|(name, _)| name.clone()));
            names.sort();
            None => self.brought_anew(module, resolve),
            plugins.of_root(root).is_some() || self.hosts.iter().any(|host| host == root)
            private_to,
            private_to: holder.private_to.clone(),
            read.push((holder, brought));
            refused: self.is_refused(header, resolve),
            return Arc::clone(known);
            return brought.unfoldable.contains(name);
            return known.clone();
            return None;
            return None;
            return rows.filter(|it| counts(&it.0)).cloned().collect();
            return;
            return;
            rows.extend((names.iter()).filter_map(|name| self.row(&holder, name, resolve)));
            self.give_its_rows(&mut holder, resolve);
            self.index(read);
            self.lines.holders.insert(name.clone(), holder.into());
            self.read(first_name(module), resolve, &mut |_| {});
            self.take_the_lines(resolve);
            self.tree.keep_no_rows();
            self.walk(root, resolve, (false, &mut |_| {}));
            shows: false,
            Some(Arc::new(TextSet::from_iter(
            Some(known) => Arc::clone(known),
            Some(Ok(Some(header))) => self.brought_by(module, &header, resolve),
            spelling: name.to_string(),
            through,
            todo.extend(next.filter(|it| met.insert(it.clone())));
            tree,
            true => true,
            unfoldable: item.is_some() && self.unfolds(&holder.name, name, resolve),
            walked: Vec::new(),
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
            } else if path.form != Some(LeafForm::Module)
        #[cfg(test)]
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &self,
        (all || !reader.tree.met_a_circle).then_some(rows)
        (all, each): (bool, Each<'_>),
        (all, each): (bool, Each<'_>),
        (globbed.get(name).into_iter().flatten()).any(|(below, _)| {
        (header.paths.iter()).any(|path| path.syntax && !hosted(first_name(&path.whole)))
        (holder, name): (&str, &str),
        (holder, name): (&str, &str),
        (libraries.iter()).for_each(|it| self.reader.read(it, &mut self.resolve, each));
        (module, item): (&str, Option<&str>),
        (self.brought).insert(module.to_string(), Arc::clone(&brought));
        (self.globbed).insert(module.to_string(), Arc::clone(&globbed));
        // (a name that passes on an item of another module is no item of this one)
        // (a row that takes its module at levels is no way to the module's items at any level)
        // (as a module of another library sees it: none has the empty name)
        // (lines that go round in a circle tell nothing)
        // (most files have no child and no `pub` line, and their headers are long)
        // (what a module names covers what a glob brings)
        [all, there]: [bool; 2],
        brought
        brought
        counts: impl Fn(&str) -> bool,
        for (_, public, of) in brought.leaves.iter().filter(|leaf| leaf.0 == name) {
        for (Holder { name, .. }, _) in read.iter().filter(|it| it.0.shows) {
        for (holder, brought) in &mut read {
        for (holder, brought) in read {
        for (library, walked) in std::mem::take(&mut self.walked) {
        for (path, found) in found.filter(|it| it.0.block.is_none()) {
        for glob in &self.brought(module, resolve).globs {
        for it in names {
        for path in header.iter().flat_map(|it| &it.paths) {
        from: &str,
        globbed
        header.is_none_or(|it| (it.paths.iter()).any(|it| it.public && it.block.is_none()))
        holder.shows = all || self.shows(name, resolve);
        if !all {
        if !covered && !its_own && children.is_none_or(|all| line_of(&all, name).is_none()) {
        if !self.tree.shows_no_row(name, resolve) {
        if brought.leaves.iter().any(|leaf| leaf.0 == name) {
        if brought.refused {
        if let Some(known) = self.globbed.get(module) {
        if let Some(known) = self.meant.get(&asked) {
        if let Some(text) = of_a_file.then(|| resolve.read(name).ok()).flatten() {
        if self.lines.libraries.contains(library) {
        if self.through.is_none() {
        if self.tree.stack.exhausted() {
        if self.walked.is_empty() {
        leaves.chain(globbed.map(|it| it.0)).cloned().collect()
        let (brought, globbed) = (self.brought(module, resolve), self.globbed(module, resolve));
        let (module, item) = match (items.as_deref(), holder.modules.get(name)) {
        let (mut meant, mut covered) = (Vec::new(), false);
        let (mut todo, mut read) = (vec![root.to_string()], Vec::new());
        let (mut todo, mut rows) = (vec![root.to_string()], Vec::new());
        let all = all || EVERY_PATH.get();
        let all = ModuleExports::seen_whole_from(holder, from);
        let asked = ((holder.to_string(), name.to_string()), [all, there]);
        let brought = Arc::new(brought);
        let brought = match read.then(|| self.tree.header_of(module, resolve)) {
        let brought = self.brought(holder, resolve);
        let brought = self.brought(holder, resolve);
        let children = children.iter().flat_map(|all| all.iter());
        let children = self.tree.children_of(holder, resolve);
        let children = self.tree.children_of(name, resolve);
        let found = header.paths.iter().zip(found);
        let found = self.tree.find_all(header, module, resolve);
        let globbed = (globbed.sorted()).filter(|(_, by)| by.iter().any(|glob| glob.1));
        let globbed = Arc::new(globbed);
        let globbed = self.globbed(holder, resolve);
        let header = self.tree.header_of(name, resolve).ok().flatten();
        let header = self.tree.header_of(name, resolve).ok().flatten();
        let hosted = |root: &str| {
        let items = self.meant((&holder.name, name), "", false, resolve);
        let its_own = match there && !covered && brought.globs.is_empty() {
        let leaves = (brought.leaves.iter()).filter_map(|leaf| leaf.1.then_some(&leaf.0));
        let lines = &self.reader.lines;
        let meant = self.meant_anew((holder, name), [all, there], resolve);
        let mut above = TextSet::default();
        let mut brought = Brought {
        let mut globbed = Globbed::default();
        let mut holder = Holder {
        let mut met = std::collections::BTreeSet::new();
        let mut read = || {
        let mut reader = Reader::new(Some(through.to_vec()), &[], opts.limits.stack);
        let mut todo = vec![(module.to_string(), item.to_string())];
        let mut tree = Tree::new(stack);
        let name = &holder.name;
        let name = &holder.name;
        let name = std::iter::from_fn(|| todo.pop()).find(named)?;
        let named = |it: &String| resolve.named_whole(it).is_ok();
        let names = self.declared.entry(module.to_string());
        let of_a_file = resolve.plugins().leave_to_a_file(name);
        let plugins = resolve.plugins();
        let private_to = self.tree.private_to(&name).map(str::to_string);
        let read = (self.through.as_ref())
        let rows = reader.below(root, resolve, all);
        let Some(item) = item else {
        let walked = self.walk(library, resolve, (false, each));
        match self.brought.get(module) {
        meant
        meant.dedup();
        meant.extend(its_own.then(|| (holder.to_string(), name.to_string())));
        meant.sort();
        met.into_iter().collect()
        module: &str,
        names.iter().all(|it| self.rows.contains_key(it))
        names.iter().filter_map(|it| self.rows.get(it)?.as_ref())
        names.or_insert_with(&mut read).clone()
        read
        read
        Reader {
        reader.tree.below = crate::session::Lower::of(&opts.cache_below);
        reader: Reader::new(None, hosts, StackBudget::UNLIMITED),
        resolve,
        resolve: &mut Resolve<'_>,
        resolve: &mut Resolve<'_>,
        resolve: &mut Resolve<'_>,
        resolve: &mut Resolve<'_>,
        resolve: &mut Resolve<'_>,
        root: &str,
        rows
        rows: Map::default(),
        self.brought_anew(&holder.name, resolve)
        self.give_its_rows(holder, resolve);
        self.lines.libraries.insert(library.to_string());
        self.meant.insert(asked, meant.clone());
        self.meant.insert(asked.clone(), None);
        self.reader.take_the_lines(&mut self.resolve);
        self.reader.tree.stack = stack;
        self.reader.tree.stack = stack;
        self.tree.asks_for_all_rows = all;
        self.tree.forget_texts();
        self.tree.keep_the_lines_alone();
        self.tree.read.clear();
        self.walked.push((library.to_string(), walked));
        Some(holder)
        Some(meant)
        Some(Row {
        there: bool,
        todo.extend(children.map(|child| format!("{name}.{}", child.name)));
        todo.retain(|it| !matches!(self.rows.get(it), Some(Some(row)) if row.item.is_some()));
        todo: &mut Vec<String>,
        tree.for_its_rows = true;
        while let Some(it) = todo.pop() {
        while let Some(mut holder) = self.next(&mut todo, resolve, (all, &mut *each)) {
        while let Some(mut holder) = self.next(&mut todo, resolve, (all, &mut |_| {})) {
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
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
        };
        };
    ) -> Option<Arc<TextSet<String>>> {
    ) -> Option<Holder> {
    ) -> Option<Vec<Held>> {
    ) -> Option<Vec<Held>> {
    ) -> Vec<Held> {
    ) -> Walked {
    *resolve.kept().expect("it keeps what it sees") = texts;
    /// [`Brought::refused`]
    /// `None`: through all, and a library is read whole before a name is followed into it
    /// A line brings syntax for which the run has no plug-in, so the module cannot be imported.
    /// A line that is not `pub` is seen from its module and from below alone, so it leads outward only through a `pub` line there: the other modules' paths are not followed,
    /// Begins to take the lines of `library` into [`Reader::lines`], if they are not there. Where modules pass one another on in a circle, what the tree says of them goes by where it
    /// by a module and a name: the row, of those that have been asked for
    /// by module: the `pub` rows that denote it
    /// by module: those that take it by a glob
    /// by the item that a leaf names: the module that has the leaf, and the name that it brings
    /// each glob: its module, and whether it is `pub`
    /// each leaf: the name that it brings, whether it is `pub`, and from where. `None`: the header does not tell
    /// entered the circle. So it begins each library with no rows kept, and what is read does not go by who asked first.
    /// Finishes what [`Reader::read`] began, for the libraries that have been walked.
    /// Follows the lines of what has been read, before anything is asked.
    /// Follows the paths of the modules that show a line, and of those above them.
    /// Follows those of `names` that have not been. `stack`: the calling thread's.
    /// it may have a `pub` line
    /// its rows that denote modules, if it shows
    /// Reads the headers of `libraries`. `stack`: the calling thread's.
    /// such modules alone.
    /// The items that `name` means in the table of `holder`, as the module `from` sees it, each where it is declared. `there`: it is known to mean one. `None`: the headers do not tell.
    /// the libraries whose lines are yet to be taken
    /// The module declares nothing that a line of it brings. (One that a plug-in builds could declare a constructor so: that is not seen.)
    /// The modules at and below `root`. `all`: the paths of each are followed at its turn.
    /// the names that `pub` leaves marked `unfoldable` bring, and the modules of such globs
    /// The names that may denote the module `module`, or its item `item`, in those modules of the libraries read so far of which `counts` holds. The way there is followed through
    /// The names that the `pub` lines of `module` may bring.
    /// The next of the modules `todo`, to which its children are added.
    /// the paths of all modules are followed, which must change nothing but the cost
    /// the roots of plug-ins of which the resolver does not know
    /// The row of `holder` under `name`, if that means one item of another module there, or a module.
    /// The rows of those of `names` that have been followed and have one.
    /// unless there is a circle, which they may enter.
    /// Whether `holder` passes on with `name` the right to unfold it, if the item gives one. (A leaf so marked is refused where it has no such right to pass on.)
    /// Whether each of `names` has been followed.
    /// Whether the module may have a `pub` line, by its header.
    alone: bool,
    brought: Map<String, Arc<Brought>>,
    declared: Map<String, Option<Arc<TextSet<String>>>>,
    fn below(&mut self, root: &str, resolve: &mut Resolve<'_>, all: bool) -> Vec<Row> {
    fn brought(&mut self, module: &str, resolve: &mut Resolve<'_>) -> Arc<Brought> {
    fn brought_anew(&mut self, module: &str, resolve: &mut Resolve<'_>) -> Arc<Brought> {
    fn brought_by(&mut self, module: &str, header: &Header, resolve: &mut Resolve<'_>) -> Brought {
    fn declared(
    fn follow(&mut self, holder: &mut Holder, resolve: &mut Resolve<'_>) -> Arc<Brought> {
    fn followed(&mut self, mut read: Walked, resolve: &mut Resolve<'_>) -> Walked {
    fn give_its_rows(&mut self, holder: &mut Holder, resolve: &mut Resolve<'_>) {
    fn globbed(&mut self, module: &str, resolve: &mut Resolve<'_>) -> Arc<Globbed> {
    fn index(&mut self, read: Walked) {
    fn is_refused(&self, header: &Header, resolve: &Resolve<'_>) -> bool {
    fn meant(
    fn meant_anew(
    fn names_shown(&mut self, module: &str, resolve: &mut Resolve<'_>) -> Vec<String> {
    fn new(through: Option<Vec<String>>, hosts: &[String], stack: StackBudget) -> Reader {
    fn next(
    fn read(&mut self, library: &str, resolve: &mut Resolve<'_>, each: Each<'_>) {
    fn row(&mut self, holder: &Holder, name: &str, resolve: &mut Resolve<'_>) -> Option<Row> {
    fn shows(&mut self, name: &str, resolve: &mut Resolve<'_>) -> bool {
    fn take_the_lines(&mut self, resolve: &mut Resolve<'_>) {
    fn unfolds(&mut self, holder: &str, name: &str, resolve: &mut Resolve<'_>) -> bool {
    fn walk(
    globbed: Map<String, Arc<Globbed>>,
    globs: Map<String, Vec<String>>,
    globs: Vec<(String, bool)>,
    holders: Map<String, Arc<Holder>>,
    hosts: &[String],
    hosts: Vec<String>,
    leaves: Map<Held, Vec<Held>>,
    leaves: Vec<(String, bool, Option<Held>)>,
    let mut resolve = ProjectModules::new(project.clone(), 0);
    let mut rows = |all: bool| {
    libraries: TextSet<String>,
    lines: Lines,
    meant: Map<(Held, [bool; 2]), Option<Vec<Held>>>,
    modules: Map<String, Vec<Held>>,
    modules: Rows,
    name: String,
    OfFiles {
    opts: &crate::session::CheckOptions,
    private_to: Option<String>,
    project: &crate::project::Project,
    pub(crate) fn follow(&mut self, names: &[Held], stack: StackBudget) {
    pub(crate) fn knows(&self, names: &[Held]) -> bool {
    pub(crate) fn may_denote(
    pub(crate) fn read(&mut self, libraries: &[String], stack: StackBudget, each: Each<'_>) {
    pub(crate) fn rows<'s>(&'s self, names: &'s [Held]) -> impl Iterator<Item = &'s Row> {
    pub(crate) fn take_the_lines(&mut self) {
    pub(crate) static EVERY_PATH: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    reader: Reader,
    refused: bool,
    resolve: &mut Resolve<'_>,
    resolve: ProjectModules,
    root: &str,
    rows(false).or_else(|| rows(true)).expect("all were read")
    rows: Map<Held, Option<Row>>,
    shows: bool,
    texts: Kept,
    through: &[String],
    through: Option<Vec<String>>,
    tree: Tree,
    unfoldable: TextSet<String>,
    walked: Vec<(String, Walked)>,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
#[cfg(test)]
#[derive(Default)]
#[derive(Default)]
) -> OfFiles {
) -> Vec<Row> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! No module is checked for it. The `use` lines say what a module passes on, and where they do not tell what a name means there, nothing is said of the name.
//! What the modules of a library pass on, by their headers alone ([`crate::passes`]).
/// A module to which `mod` lines lead from its library's root.
/// An item: a module that has it in its table, and its name there.
/// another library it is left: the table of that library says where it goes on. Of `opts`: the stack, and the directories below the cache.
/// By name, the globs of a module that may bring it: each one's module, and whether it is `pub`.
/// Called with the text of each module that is read.
/// followed when somebody asks for what it may lead to.
/// Modules, each with what it brings if its paths have been followed.
/// The lines of the libraries that have been read whole, by what they name.
/// The rows by which the module `root` and those below it pass something on. A name is followed to where it is declared, through the libraries `through`. At a module of
/// The rows of a project's libraries of files, as [`passed_on_below`] gives them through all libraries, found by what they denote. A library's lines are indexed once, and a name is
/// What the `use` lines of a module bring, modules apart.
/// What the files of `project` pass on, for a run that has plug-ins for the roots `hosts` and has read `texts`.
impl OfFiles {
impl Reader {
pub fn passed_on_below(
pub(crate) fn passed_on_beside(
pub(crate) mod homes;
pub(crate) struct OfFiles {
struct Brought {
struct Holder {
struct Lines {
struct Reader {
thread_local! {
type Each<'e> = &'e mut dyn FnMut(&crate::session::ModuleText);
type Globbed = Map<String, Vec<(String, bool)>>;
type Held = (String, String);
type Walked = Vec<(Holder, Option<Arc<Brought>>)>;
use antt_terms::StackBudget;
use antt_text::show::first_name;
use crate::hash::TextSet;
use crate::passes::Row;
use crate::session::{Modules, ProjectModules};
use crate::token::may_show_a_line;
use std::sync::Arc;
use super::{Header, Kept, LeafForm, Map, ModuleExports, Resolve, Rows, Tree, line_of};
}
}
}
}
}
}
}
}
}
}
