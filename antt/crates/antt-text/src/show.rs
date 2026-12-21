// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A core term as data, and antt's spelling of it.
//!
//! Printing a term takes two steps. [`crate::copy::Copier`] walks a kernel term and copies it out of the
//! arena into a [`Term`], which owns everything it holds. [`layout`] then spells a `Term` in the core text
//! format. A front end with another syntax writes its own function in `layout`'s place.
//!
//! The two together print what `crate::print::Printer` prints, byte for byte. ([`layout_as`] spells two forms otherwise for a
//! reader of the surface language: [`Syntax::Surface`].)
//!
//! (No name is imported for the whole file: a test in antt-elab reads this file's type definitions to see
//! that none can hold a handle into a session.)

/// How a name is written into the format that a text is meant to be read back by.
pub type NameWriter = for<'s> fn(&'s str) -> std::borrow::Cow<'s, str>;

/// Which language's reader a term is spelled for ([`layout_as`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Syntax {
    /// the core text format, which `crate::parser` reads
    Core,
    /// The core text format, but for the forms that lose nothing by being spelled as the surface language reads them.
    /// A projection is `r.f` where that is read so, and else `(r).f`. A record value whose fields are `0`, `1` and so on is the tuple `(a, b)`.
    /// An implicit argument is written `{x = t}`, or left out where a printed argument determines it ([`Node::Implicit`]).
    /// So is an implicit argument of a record's field where the text tells which record the
    /// field is of; else it is written like an explicit one. The level arguments of an application's head are left
    /// out where its arguments determine them. A path or a cube applied to its dimensions is `p i`. A path
    /// constructor that is given all its data type's parameters is written without them and without its level arguments.
    /// An abstraction over dimensions is `λ i j. t`.
    /// An extension type is `(i j : 𝕀) → A [ φ ↦ u ]`, a system `[ φ ↦ u ]`, a partial element's type
    /// `[ φ ] → A`, a subtype `A [ φ ↦ u ]` if the faces cover its cofibration. An application of
    /// an operator is `a + b` where the file reads it so. A field of a value that an `open` line opened is
    /// written by the name that the line gave it. The true and the false cofibration are `0 = 0` and `0 = 1`.
    /// A face's proof is not written, `u 0`; a partial element is its body; `in_s` and `out_s` are not written; a
    /// composition is `hcom r s a [ φ ↦ j. u ]`, its cap first and without its type; a path type over a line of types is the
    /// extension type. A coercion along a data type's parameters is `tcoe r s (i. X p̄) u`, without the indices of `u`.
    Surface,
}

/// The module that a term is shown to a reader of (`Copier::at_home`). The default is no module.
#[derive(Clone, Default, PartialEq, Eq, Debug)]
pub struct Home {
    /// what the names of the module's own items begin with: `lib.M.`
    pub prefix: std::sync::Arc<str>,
    /// the same for each module beneath it whose items can stand in a term shown to that reader: `lib.M.S.`. For
    /// a module of an import graph: those that it reaches through its imports
    pub beneath: Vec<std::sync::Arc<str>>,
    /// how the items of OTHER modules (in a host's term: lent own items too) can be written in the module otherwise than by their whole names, because a `use` line of
    /// its header brings them, or brings their module, or a module above theirs, under a qualifier. Whoever sets it answers for this: nowhere in the module does
    /// what is written mean anything else, but where a variable, a label or a `where`-bound function hides its first name, as one
    /// may hide an own item, or a name does that a reader takes the first name for
    pub ways: Ways,
    /// the operators, the module's own and others', that can be used in operator form everywhere in the module: each one's whole
    /// name, sorted. One has a fixity that is in scope in the whole file, or is closed and needs none
    pub operators: std::sync::Arc<[std::sync::Arc<str>]>,
    /// the fixities of those of [`Home::operators`] that have one (a closed operator needs none): each one's whole name, sorted
    pub fixities: std::sync::Arc<[(std::sync::Arc<str>, Fixity)]>,
    /// where libraries are mounted for the module's text
    pub mounts: Mounts,
    /// the openers of the syntax that the module's header brings, `⟦` of `⟦◌⟧`, sorted ([`Home::opens_syntax`])
    pub openers: std::sync::Arc<[String]>,
}

/// The paths at which libraries are mounted for the texts of one library, each with that library's name. Such a text writes the path for the name.
#[derive(Clone, Default, PartialEq, Eq, Debug)]
pub struct Mounts {
    /// at the top: each begins a path in every text of the library
    pub top: AtTheTop,
    /// In a library's own tree, of whatever library: each by the whole name of the child that it is. The child of that name is the mounted library's root, for every reader.
    pub children: std::sync::Arc<[(String, String)]>,
    /// The paths at which libraries are mounted for themselves, sorted by the library's name: one list for all texts. Those of undeclared libraries lead nowhere from here, and it serves [`Mounts::in_a_mark`] alone.
    pub for_themselves: std::sync::Arc<[(String, String)]>,
    /// the names of the declared dependencies, sorted
    pub declared: std::sync::Arc<[String]>,
    /// the library whose texts these are
    pub of: String,
}

/// [`Mounts::top`], in the order of the paths.
#[derive(Clone, Default, PartialEq, Eq, Debug)]
pub struct AtTheTop {
    paths: std::sync::Arc<[(String, String)]>,
    /// the places in `paths`, in the order of the libraries' names
    by_library: std::sync::Arc<[usize]>,
}

impl FromIterator<(String, String)> for AtTheTop {
    fn from_iter<I: IntoIterator<Item = (String, String)>>(all: I) -> AtTheTop {
        let mut paths = Vec::from_iter(all);
        paths.sort_by(|a, b| a.0.cmp(&b.0));
        AtTheTop::over(paths.into())
    }
}

impl std::ops::Deref for AtTheTop {
    type Target = [(String, String)];
    fn deref(&self) -> &Self::Target {
        &self.paths
    }
}

impl AtTheTop {
    /// `paths` must be sorted by path.
    fn over(paths: std::sync::Arc<[(String, String)]>) -> AtTheTop {
        let mut by_library = Vec::from_iter(0..paths.len());
        by_library.sort_by_key(|&at| &paths[at].1);
        let by_library = by_library.into();
        AtTheTop { paths, by_library }
    }

    fn at(&self, path: &str) -> Option<&str> {
        let (at, library) = self[..self.partition_point(|(at, _)| **at <= *path)].last()?;
        (at == path).then_some(library)
    }

    /// The paths at which `library` is mounted.
    pub fn of<'s>(&'s self, library: &'s str) -> impl Iterator<Item = &'s str> {
        let from = (self.by_library).partition_point(|&at| *self[at].1 < *library);
        let all = self.by_library[from..].iter().map(|&at| &self[at]);
        (all.take_while(move |it| it.1 == library)).map(|it| &*it.0)
    }
}

/// What follows `at`, a path of plain names, in `path`, if that begins with it: nothing, or a dot and names.
fn behind<'p>(at: &str, path: &'p str) -> Option<&'p str> {
    (at.split('.').enumerate()).try_fold(path, |rest, (k, name)| {
        let rest = if k == 0 {
            rest
        } else {
            rest.strip_prefix('.')?
        };
        let next = first_name(rest);
        (crate::atoms::canonical(next) == name).then(|| &rest[next.len()..])
    })
}

impl Mounts {
    /// [`Mounts::whole`] of a path that came to a library by another way than its first names: `whole` is the path from that library's name on. `None`: it leads to no mount below that.
    /// With it: how many names of `whole` the new library's name stands for.
    pub fn whole_below(&self, whole: &str) -> Option<(String, usize)> {
        let (below, _) = self.whole(&self.written_by_the_top(whole))?;
        let names = |path: &str| path.split('.').count();
        let fewer = (names(whole) + 1).checked_sub(names(&below))?;
        (fewer > 1).then_some((below, fewer))
    }

    /// [`Mounts::whole_below`], if the path by which the text writes `whole` begins with a mount at the top.
    pub fn below_as_written(&self, whole: &str) -> Option<(String, usize)> {
        self.whole(&crate::atoms::canonical(&self.written(whole)))?;
        self.whole_below(whole)
    }

    /// Whether a mount at the top lies on `whole`, a path from a library's name on, below a place where that library stands: a mount of it, or else its name.
    pub fn cover(&self, whole: &str) -> bool {
        let library = first_name(whole);
        let by_name = self.top.of(library).next().is_none().then_some(library);
        self.top.of(library).chain(by_name).any(|at| {
            let path = format!("{at}{}", &whole[library.len()..]);
            (self.whole(&crate::atoms::canonical(&path)))
                .is_some_and(|(_, names)| names > at.split('.').count())
        })
    }

    /// If `path` begins with one of the paths, the longest: `path` with the library's name in its stead, and how many names that path has.
    pub fn whole(&self, path: &str) -> Option<(String, usize)> {
        if self.top.is_empty() {
            return None;
        }
        let told = |at: &str, library: &str, rest: &str| {
            (format!("{library}{rest}"), at.split('.').count())
        };
        if path.contains(crate::atoms::ESCAPE_OPEN) {
            let begun = (self.top.iter())
                .filter_map(|(at, library)| Some(told(at, library, behind(at, path)?)));
            return begun.max_by_key(|(_, names)| *names);
        }
        let dots = path.rmatch_indices('.').map(|(dot, _)| dot);
        (std::iter::once(path.len()).chain(dots))
            .map(|end| path.split_at(end))
            .find_map(|(at, rest)| Some(told(at, self.top.at(at)?, rest)))
    }

    /// How the text writes the whole name, or the path from a library's name on, `whole`.
    pub fn written<'w>(&self, whole: &'w str) -> std::borrow::Cow<'w, str> {
        let first = first_name(whole);
        match self.only_a_child(first) {
            Some(child) => {
                let below = format!("{child}{}", &whole[first.len()..]);
                self.written_by_the_top(&below).into_owned().into()
            }
            None => self.written_by_the_top(whole),
        }
    }

    /// How a mark shows the whole name of an item that the text cannot write: by the path at which the item's library is mounted for itself, if it has one and is neither the text's own library
    /// nor a declared dependency; else by the text's own mounts.
    pub fn in_a_mark<'w>(&self, whole: &'w str) -> std::borrow::Cow<'w, str> {
        let first = first_name(whole);
        let plain = crate::atoms::canonical(first);
        let near =
            self.of == plain || (self.declared.binary_search_by(|it| (**it).cmp(&plain))).is_ok();
        let from = (self.for_themselves).partition_point(|(_, library)| **library < *plain);
        let its = self.for_themselves[from..].iter();
        let its = its.take_while(|(_, library)| !near && *library == plain);
        match its.min_by_key(|(at, _)| Ways::rank(at)) {
            Some((at, _)) => format!("{at}{}", &whole[first.len()..]).into(),
            None => self.written(whole),
        }
    }

    fn written_by_the_top<'w>(&self, whole: &'w str) -> std::borrow::Cow<'w, str> {
        let first = first_name(whole);
        let plain = crate::atoms::canonical(first);
        let paths = (self.top.of(&plain)).map(|at| format!("{at}{}", &whole[first.len()..]));
        // (of several, the best that no longer mount covers)
        let covered = |path: &str| self.meant(path).as_deref() != Some(whole);
        let best =
            paths.min_by(|a, b| (covered(a), Ways::rank(a)).cmp(&(covered(b), Ways::rank(b))));
        best.map_or(whole.into(), Into::into)
    }

    /// The shortest beginning of `path` that is no folder on the way to a mount, or all of it; and the folder in which that would lie.
    pub fn past_the_folders<'p>(&self, path: &'p str) -> (&'p str, &'p str) {
        let (mut folder, mut past) = ("", "");
        for end in (path.match_indices('.').map(|(dot, _)| dot)).chain([path.len()]) {
            (folder, past) = (past, &path[..end]);
            if !self.lie_below(past) {
                break;
            }
        }
        (past, folder)
    }

    /// Whether the library `name` is mounted, and nothing stands at its name: so the text cannot write that.
    pub fn hide(&self, name: &str) -> bool {
        let name = &*crate::atoms::canonical(name);
        let is_own =
            |(child, library): &(String, String)| library == name && first_name(child) == self.of;
        (self.top.of(name).next().is_some() || self.children.iter().any(is_own))
            && self.whole(name).is_none()
    }

    /// Whether nothing is mounted for these texts, at the top or in their own tree.
    pub fn is_empty(&self) -> bool {
        self.top.is_empty() && self.own().next().is_none()
    }

    fn own(&self) -> impl Iterator<Item = &(String, String)> {
        (self.children.iter()).filter(|(child, _)| first_name(child) == self.of)
    }

    /// The libraries that are mounted in these texts' own tree.
    pub fn own_libraries(&self) -> std::collections::BTreeSet<&str> {
        self.own().map(|(_, library)| &**library).collect()
    }

    /// [`Mounts::child`], by the name of its parent and its own.
    pub fn child_of(&self, parent: &str, child: &str) -> Option<&(String, String)> {
        let is = |whole: &str| {
            whole.len() == parent.len() + 1 + child.len()
                && (whole.strip_prefix(parent)).and_then(|it| it.strip_prefix('.')) == Some(child)
        };
        self.children.iter().find(|(it, _)| is(it))
    }

    /// The child of the whole name `child` and the library that it is, if one is mounted there.
    pub fn child(&self, child: &str) -> Option<&(String, String)> {
        self.children.iter().find(|(it, _)| it == child)
    }

    /// Whether one library is mounted at two places of these texts' own tree.
    pub fn a_library_is_several_children(&self) -> bool {
        let mut met = std::collections::BTreeSet::new();
        self.own().any(|(_, library)| !met.insert(library))
    }

    /// The child by which these texts write the library `name`, if it is mounted in their own tree alone: the first that is listed.
    pub fn only_a_child(&self, name: &str) -> Option<&str> {
        let name = crate::atoms::canonical(name);
        let (child, _) = self.own().find(|(_, library)| *library == name)?;
        self.top.of(&name).next().is_none().then_some(child)
    }

    /// The whole names that `path` from the top may come to: by the mounts at the top, and then through each child at which a library is mounted. Whether a line declares the child, and who
    /// may name it, is not asked.
    pub fn readings(&self, path: &str) -> impl Iterator<Item = String> {
        let whole = (self.whole(path)).map_or(path.to_string(), |(whole, _)| whole);
        let further = |whole: &String| {
            (self.children.iter())
                .find_map(|(child, library)| Some(format!("{library}{}", behind(child, whole)?)))
        };
        // (each step leads into a dependency, and those make no cycle)
        std::iter::successors(Some(whole), further).take(self.children.len() + 1)
    }

    /// The names with which the paths at the top begin.
    pub fn first_names(&self) -> std::collections::BTreeSet<&str> {
        self.top.iter().map(|(at, _)| first_name(at)).collect()
    }

    /// What a text means by `path`, which begins at the top: the path from a library's name on. `None`: it begins with a name that is hidden.
    pub fn meant(&self, path: &str) -> Option<String> {
        let by_name = || (!self.hide(first_name(path))).then(|| path.to_string());
        self.whole(path).map(|(whole, _)| whole).or_else(by_name)
    }

    /// Whether one of the paths goes on below `path`.
    pub fn lie_below(&self, path: &str) -> bool {
        if self.top.is_empty() {
            return false;
        }
        let path = &*crate::atoms::canonical(path);
        let below = |at: &str| at.strip_prefix(path).is_some_and(|it| it.starts_with('.'));
        let before = |(at, _): &(String, String)| at.bytes().lt(path.bytes().chain(*b"."));
        (self.top.get(self.top.partition_point(before))).is_some_and(|(at, _)| below(at))
    }
}

/// How an operator associates (`infix`, `infixl`, `infixr`).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Assoc {
    Non,
    Left,
    Right,
}

/// An operator's fixity, as a fixity line of the surface language states it: `infixl 6`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Fixity {
    pub assoc: Assoc,
    pub level: u32,
}

/// What the layout knows of an operator that is written in operator form: whether its name begins and ends with a place, and its
/// fixity, if it has one.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Operator {
    pub leads: bool,
    pub trails: bool,
    pub fixity: Option<Fixity>,
}

impl Operator {
    pub fn named(name: &str, fixity: Option<Fixity>) -> Operator {
        Operator {
            leads: name.starts_with(crate::atoms::HOLE),
            trails: name.ends_with(crate::atoms::HOLE),
            fixity,
        }
    }

    /// Whether `operand`, itself in operator form, is read back as this operator's operand at `place` with no parentheses around it
    /// (spec §2.4, "The parser"). Between two parts anything is: what stands there is read to the next part, whatever its level. So
    /// is a closed operator anywhere. Any other has to bind tighter than this one; or as tightly, where both are infix, associate
    /// alike, and the operand stands on the side to which they associate.
    pub fn takes_bare(self, place: Place, operand: Operator) -> bool {
        if place == Place::Between || (!operand.leads && !operand.trails) {
            return true;
        }
        let (Some(own), Some(its)) = (self.fixity, operand.fixity) else {
            return false;
        };
        let side = match place {
            Place::First => Assoc::Left,
            _ => Assoc::Right,
        };
        let infix = |o: Operator| o.leads && o.trails;
        its.level > own.level || (its == own && own.assoc == side && infix(self) && infix(operand))
    }
}

/// The whole names of a program make a tree: `lib`, `lib.M`, `lib.M.x`. A start is a text that stands for one node of it at the top level of a
/// module: `x` for the item `lib.M.x` after `use lib.M.{x}`; `M` for the module `lib.M` after `use lib.M`, or `Q` after `use lib.M as Q`;
/// `Q.x` for each row `x` of the table behind `Q`, an item of that module or one that it passes on from another.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Start {
    /// the node's whole name
    pub node: std::sync::Arc<str>,
    /// what is written for it
    pub text: std::sync::Arc<str>,
    /// the node is a module: behind the text, what lies below the node can be written too
    pub module: bool,
}

/// What a name passes for the parameters of its item's `module` line: a step for each `use` line on the way to the item, the nearest first. Lines in a row that give levels alone are one step, and what stands before levels that name no parameter is left out if more steps follow.
///
/// Beside them may stand fewer steps that come to the same ([`Passes::by_way_of`]). Two are equal if their own steps are.
#[derive(Clone, Debug, Default)]
pub struct Passes(Option<std::sync::Arc<[Vec<Step>; 2]>>);

impl PartialEq for Passes {
    fn eq(&self, other: &Passes) -> bool {
        self.steps() == other.steps()
    }
}

impl Eq for Passes {}

/// What a `use` line gives to a module, over the parameters in scope where the line stands.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Step {
    /// `None`: it is over a parameter for which nothing was given, and the scope checker refuses the name
    Levels(Vec<Option<antt_terms::level::Level>>),
    /// levels and terms: the number of the row of the definition that lists them
    Terms(u32),
    /// levels and terms that a host's `let` lists: the number of its binder, and of the row of the definition that its value applies. It stands first, and in no table
    Let(u64, u32),
    /// `(a.b ..)`: what the module at hand is given, whose parameters are those of `a.b`. It stands alone ([`Passes::same`])
    Same,
}

impl Passes {
    pub fn new(levels: Vec<Option<antt_terms::level::Level>>) -> Passes {
        Passes::by((!levels.is_empty()).then_some(Step::Levels(levels)))
    }

    /// What `use (a.b ..)` gives. [`Passes::at`] drops it on either side.
    pub fn same() -> Passes {
        Passes::by([Step::Same])
    }

    /// Nothing, to a module that wants terms and to which no line has given any.
    pub fn wanting() -> Passes {
        Passes::by([Step::Levels(Vec::new()), Step::Levels(vec![None])])
    }

    pub fn is_same(&self) -> bool {
        self.steps() == [Step::Same]
    }

    pub fn by(steps: impl IntoIterator<Item = Step>) -> Passes {
        let steps = Vec::from_iter(steps);
        Passes((!steps.is_empty()).then(|| [steps, Vec::new()].into()))
    }

    /// These steps, worked out by `fewer`, which must come to the same and name no parameter that these do not.
    pub fn by_way_of(&self, fewer: &[Step]) -> Passes {
        Passes(
            self.0
                .as_ref()
                .map(|it| [it[0].clone(), fewer.to_vec()].into()),
        )
    }

    pub fn steps(&self) -> &[Step] {
        self.0.as_deref().map_or(&[], |it| &it[0])
    }

    /// The steps by which to work out what is passed.
    pub fn fewest(&self) -> &[Step] {
        match self.0.as_deref() {
            Some([_, fewer]) if !fewer.is_empty() => fewer,
            _ => self.steps(),
        }
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_none()
    }

    /// The levels, if one step of levels is all.
    pub fn levels(&self) -> &[Option<antt_terms::level::Level>] {
        match self.steps() {
            [Step::Levels(levels)] => levels,
            _ => &[],
        }
    }

    /// The rows of the steps that give terms, among the fewer too.
    pub fn rows(&self) -> impl Iterator<Item = u32> {
        let all = self.0.iter().flat_map(|it| it.iter().flatten());
        all.filter_map(|step| match step {
            Step::Terms(row) | Step::Let(_, row) => Some(*row),
            Step::Levels(_) | Step::Same => None,
        })
    }

    /// Whether the first step names no level parameter but the first `levels`.
    pub fn begins_below(&self, levels: u32) -> bool {
        match self.steps().first() {
            Some(Step::Levels(first)) => first.iter().flatten().all(|l| l.params_below(levels)),
            _ => true,
        }
    }

    /// Whether the item itself gets terms.
    pub fn gives_terms(&self) -> bool {
        matches!(self.steps().last(), Some(Step::Terms(_) | Step::Let(..)))
    }

    /// The binder of [`Step::Let`].
    pub fn binder(&self) -> Option<u64> {
        match self.steps() {
            [Step::Let(it, _), ..] => Some(*it),
            _ => None,
        }
    }

    /// Whether no [`Step::Let`] stands but the first step, among the fewer too.
    pub fn has_no_later_let(&self) -> bool {
        let a_let = |it: &Step| matches!(it, Step::Let(..));
        let (all, fewest) = (self.steps(), self.fewest());
        ![all, fewest].iter().any(|it| it.iter().skip(1).any(a_let))
            && (fewest.first()).is_none_or(|it| !a_let(it) || Some(it) == all.first())
    }

    pub fn all_given(&self) -> bool {
        let lacks = |step: &Step| matches!(step, Step::Levels(levels) if levels.contains(&None));
        !self.steps().iter().any(lacks)
    }

    /// These steps, which begin over the parameters of a `module` line that `takes` so many levels and terms, where `given` is passed for those. With nothing given, levels
    /// that are just those parameters, in order, pass nothing, so that they can be written at the item. Terms over parameters that are not given come to one level, `None`.
    pub fn at(&self, takes: (u32, u32), given: &Passes) -> Passes {
        if self.is_same() {
            return given.clone();
        }
        if given.is_same() {
            return self.clone();
        }
        let nothing = Passes::default();
        let given = match *given == Passes::wanting() {
            true => &nothing,
            false => given,
        };
        let all = self.own_steps_at(takes, given);
        let has = |it: &Passes| it.fewest().len() < it.steps().len();
        if has(&all) || !(has(self) || has(given)) {
            return all;
        }
        let fewest = |it: &Passes| Passes::by(it.fewest().to_vec());
        let fewer = fewest(self).own_steps_at(takes, &fewest(given));
        match fewer.all_given() && fewer.steps().len() < all.steps().len() {
            true => all.by_way_of(fewer.steps()),
            false => all,
        }
    }

    fn own_steps_at(&self, takes: (u32, u32), given: &Passes) -> Passes {
        use antt_terms::level::{Level, LevelParam};
        let Some((first, rest)) = self.steps().split_first() else {
            return Passes::default();
        };
        let itself = |(k, l): (u32, &Option<Level>)| *l == Some(Level::param(LevelParam(k), 0));
        let (before, last) = match given.steps() {
            [before @ .., Step::Levels(last)] => (before, &last[..]),
            all => (all, &[][..]),
        };
        let at = |l: &Option<Level>| {
            let (least, over) = l.as_ref()?.summands();
            let least = Level::from_summands(least, &[])?;
            over.iter().try_fold(least, |l, (p, up)| {
                let given = last.get(p.0 as usize)?.as_ref()?;
                Some(l.max(&given.plus(u32::try_from(*up).ok()?)?))
            })
        };
        let closed = |l: &Option<Level>| l.as_ref().is_some_and(|l| l.params_below(0));
        let none = [Step::Levels(Vec::new())];
        let (before, first) = match first {
            Step::Levels(levels) if !rest.is_empty() && levels.iter().all(closed) => {
                return self.clone();
            }
            Step::Levels(levels)
                if given.is_empty()
                    && rest.is_empty()
                    && levels.len() == takes.0 as usize
                    && (0..).zip(levels).all(itself) =>
            {
                return Passes::default();
            }
            Step::Levels(levels) if !given.gives_terms() => {
                (before, Step::Levels(levels.iter().map(at).collect()))
            }
            Step::Terms(_)
                if !given.gives_terms() && (takes.1 > 0 || takes.0 as usize != last.len()) =>
            {
                return Passes::new(vec![None]);
            }
            // (so that no parameter of the module at hand is taken for one of that line's)
            first if given.is_empty() => (&none[..], first.clone()),
            first => (given.steps(), first.clone()),
        };
        Passes::by(before.iter().chain([&first]).chain(rest).cloned())
    }

    /// The levels for a `module` line with `takes` level parameters at which these steps come to `wanted`, if there are any: the largest, and 0 for a parameter that they do not name.
    pub fn given_for(&self, takes: u32, wanted: &Passes) -> Option<Passes> {
        let [on, at_most] = [self, wanted].map(|it| match it.steps() {
            [Step::Levels(first), ..] => &first[..],
            _ => &[],
        });
        let one = |k: u32| {
            let bounds = on.iter().zip(at_most).filter_map(|(on, most)| {
                let n = on.as_ref()?.summands().1.iter().find(|it| it.0.0 == k)?.1;
                let (least, over) = most.as_ref()?.summands();
                let less = |&(p, up): &(_, u64)| Some((p, up.checked_sub(n)?));
                let over = Vec::from_iter(over.iter().filter_map(less));
                Some((least.saturating_sub(n), over))
            });
            let below_both = |(least, over): (u64, Vec<_>), (its, theirs): (u64, Vec<(_, u64)>)| {
                let in_both =
                    |(p, up): (_, u64)| Some((p, up.min(theirs.iter().find(|it| it.0 == p)?.1)));
                let over = over.into_iter().filter_map(in_both).collect();
                (least.min(its), over)
            };
            let (least, over) = bounds.reduce(below_both).unwrap_or_default();
            antt_terms::level::Level::from_summands(least, &over)
        };
        let given = Passes::new((0..takes).map(one).collect());
        (self.at((takes, 0), &given) == *wanted).then_some(given)
    }

    /// As text, for a hash or a file: `2 0+1 1+0;_` is `{2 ⊔ (ℓ₀ + 1) ⊔ ℓ₁, _}`. A row stands by its `name` behind a `=`, [`Step::Same`] is `..`, and a line ends between two steps. A line `>` stands before the fewer steps.
    pub fn text(&self, name: &dyn Fn(u32) -> String) -> String {
        let one = |l: &Option<antt_terms::level::Level>| match l.as_ref().map(|l| l.summands()) {
            Some((least, over)) => (over.iter()).fold(least.to_string(), |text, (p, up)| {
                format!("{text} {}+{up}", p.0)
            }),
            None => "_".to_string(),
        };
        let step = |step: &Step| match step {
            Step::Levels(levels) => Vec::from_iter(levels.iter().map(one)).join(";"),
            Step::Terms(row) => format!("={}", name(*row)),
            Step::Let(_, row) => format!("let {}", name(*row)),
            Step::Same => "..".to_string(),
        };
        let fewer = (self.0.iter().flat_map(|it| &it[1])).map(step);
        let mut fewer = fewer.peekable();
        let mark = fewer.peek().map(|_| ">".to_string());
        Vec::from_iter(self.steps().iter().map(step).chain(mark).chain(fewer)).join("\n")
    }

    /// [`Passes::text`], read back.
    pub fn of_text(text: &str, row: &dyn Fn(&str) -> Option<u32>) -> Option<Passes> {
        use antt_terms::level::{Level, LevelParam};
        let one = |text: &str| {
            if text == "_" {
                return Some(None);
            }
            let mut words = text.split(' ');
            let least = words.next()?.parse().ok()?;
            let summand = |word: &str| {
                let (p, up) = word.split_once('+')?;
                Some((LevelParam(p.parse().ok()?), up.parse().ok()?))
            };
            let over: Option<Vec<_>> = words.map(summand).collect();
            Level::from_summands(least, &over?).map(Some)
        };
        let step = |text: &str| match text.strip_prefix('=') {
            Some(name) => row(name).map(Step::Terms),
            None if text.is_empty() => Some(Step::Levels(Vec::new())),
            None if text == ".." => Some(Step::Same),
            None => (text.split(';').map(one).collect::<Option<_>>()).map(Step::Levels),
        };
        let (own, fewer) = text.split_once("\n>\n").unwrap_or((text, ""));
        let steps = |text: &str| text.lines().map(step).collect::<Option<Vec<_>>>();
        Some(Passes::by(steps(own)?).by_way_of(&steps(fewer)?))
    }
}

/// What a row of a module's table gives to what it denotes.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Gives {
    /// how many level parameters the module's `module` line has
    pub takes: u32,
    /// over those; `None`: it gives terms
    pub levels: Option<Passes>,
}

impl Gives {
    pub fn of(takes: u32, passes: &Passes) -> Gives {
        use antt_terms::level::{Level, LevelParam};
        if passes.is_same() {
            let own = (0..takes).map(|k| Some(Level::param(LevelParam(k), 0)));
            let levels = Some(Passes::new(own.collect()));
            return Gives { takes, levels };
        }
        let levels = passes.is_empty() || (passes.all_given() && !passes.levels().is_empty());
        let levels = levels.then(|| passes.clone());
        Gives { takes, levels }
    }

    /// What a name gives that is taken through `row`, which denotes the module of this row.
    pub fn through(&self, row: &Gives) -> Gives {
        let at = |own: &Passes| match own.levels().iter().flatten().all(|l| l.params_below(0)) {
            true => Some(own.clone()),
            false => Some(own.at((self.takes, 0), row.levels.as_ref()?)),
        };
        let levels = self.levels.as_ref().and_then(at);
        Gives {
            takes: row.takes,
            levels: levels.filter(Passes::all_given),
        }
    }

    /// What `Display` wrote.
    pub fn read(text: &str) -> Option<Gives> {
        let (takes, levels) = text.split_once(':')?;
        let levels = match levels {
            "=" => None,
            _ => Some(Passes::of_text(&levels.replace(',', " "), &|_| None)?),
        };
        let takes = takes.parse().ok()?;
        Some(Gives { takes, levels })
    }
}

/// One word: `1:1,0+1` is `{ℓ₀ + 1}` over one parameter ([`Passes::text`] with commas for spaces), and `1:=` gives terms.
impl std::fmt::Display for Gives {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let text = |it: &Passes| it.text(&|_| String::new()).replace(' ', ",");
        let levels = self.levels.as_ref().map_or("=".to_string(), text);
        write!(f, "{}:{levels}", self.takes)
    }
}

/// A path to an item through rows that give arguments: `use (module {σ}).{rest}` brings it at what `gives` comes to.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Applying {
    pub module: String,
    pub rest: String,
    pub gives: Gives,
}

impl Applying {
    pub fn path(&self) -> String {
        format!("{}.{}", self.module, self.rest)
    }

    /// The levels for the module, none if the path needs none, at which the item gets the first of `levels`; and how many it gets.
    pub fn given_for(&self, levels: &[antt_terms::level::Level]) -> Option<(Passes, usize)> {
        let gives = self.gives.levels.as_ref()?;
        let passed = gives.levels().len();
        let wanted = Passes::new(levels.get(..passed)?.iter().cloned().map(Some).collect());
        let closed = gives.levels().iter().flatten().all(|l| l.params_below(0));
        let takes = if closed { 0 } else { self.gives.takes };
        Some((gives.given_for(takes, &wanted)?, passed))
    }
}

/// Fails on steps that give terms.
impl crate::wire::Wire for Passes {
    fn put(&self, to: &mut crate::wire::Out) -> Option<()> {
        self.rows().next().is_none().then_some(())?;
        self.text(&|_| String::new()).put(to)
    }

    fn take(from: &mut crate::wire::In<'_>) -> Option<Passes> {
        Passes::of_text(&String::take(from)?, &|_| None)
    }
}

/// The starts that a module's header gives ([`Start`]): the one structure from which a printer reads off how an item is written at a place.
/// Nothing is stored for a place. A nearer name that is spelled like a start's first name hides the start there, and the
/// next one counts ([`Home::written_where`]).
#[derive(Clone, Default, Debug)]
pub struct Ways {
    /// by node, and the starts of one node the best first
    starts: std::sync::Arc<[Start]>,
    /// one of them is a module's
    leads_down: bool,
    /// texts that a module's start would give for an item of the module and that mean something else, sorted ([`Ways::but_not`])
    covered: std::sync::Arc<[std::sync::Arc<str>]>,
    /// in a host's term, the names that mean something else, sorted ([`Ways::but_no_own_item_by`])
    taken: Option<std::sync::Arc<[std::sync::Arc<str>]>>,
    /// starts that stand for an item at certain levels alone, in the order of `starts` ([`Ways::and_at_levels`])
    applied: std::sync::Arc<[(Start, Passes)]>,
    firsts: Firsts,
    /// more starts, each made when its item is asked about ([`Ways::and_behind`])
    behind: Option<std::sync::Arc<Unlisted>>,
    /// of a text that has named blocks
    blocks: Option<Blocks>,
}

/// What the named blocks of a text declare, and where among them a term is shown.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Blocks {
    /// Each name behind its blocks, `X.f`, each block as `X.Y.`, and what a line brings as `X.f `, with whether it is `pub` and whether it is a constructor's; sorted. Of the names outside every block, those that constructors may share.
    names: std::sync::Arc<[(String, bool, bool)]>,
    /// the nearest block around the place, `X.Y.`
    around: std::sync::Arc<str>,
}

/// The beginnings of `name` that end in a dot, from the empty one on.
pub fn paths_in(name: &str) -> impl DoubleEndedIterator<Item = &str> + Clone {
    std::iter::once("").chain(name.match_indices('.').map(|it| &name[..=it.0]))
}

impl Blocks {
    fn named(&self, parts: [&str; 3]) -> &[(String, bool, bool)] {
        let name = parts.concat();
        let rest = &self.names[self.names.partition_point(|it| it.0 < name)..];
        &rest[..rest.partition_point(|it| it.0 == name)]
    }

    fn has(&self, path: &str, name: &str) -> bool {
        (["", "."].iter()).any(|dot| !self.named([path, name, dot]).is_empty())
    }

    fn takes(&self, path: &str, name: &str) -> bool {
        self.has(path, name) || !self.named([path, name, " "]).is_empty()
    }

    /// The blocks around the declaration of the own item `short`, from the text on. (A type may be spelled like a block: its members are not the block's.)
    fn down_to<'s>(&self, short: &'s str) -> Vec<&'s str> {
        let declares = |it: &&str| it.is_empty() || self.has(it, first_name(&short[it.len()..]));
        paths_in(short).take_while(declares).collect()
    }

    /// The ends of `short`, an own item's name, by which it can be written at the place, the shortest first. `None`: a block keeps it.
    fn own<'s>(&self, short: &'s str) -> Option<Vec<&'s str>> {
        let down = self.down_to(short);
        let (shared, below) = down.split_at(down.partition_point(|it| self.around.starts_with(it)));
        let behind = |path: &str| first_name(&short[path.len()..]);
        let dot = |it: &&str| if Some(it) == down.last() { "" } else { "." };
        let shows = |it: &&str| self.named([it, behind(it), dot(it)]).iter().any(|it| it.1);
        below.iter().all(shows).then_some(())?;
        let hides = |near: &str, it: &str| near.len() > it.len() && self.takes(near, behind(it));
        let free = |it: &&&str| !paths_in(&self.around).any(|near| hides(near, it));
        Some(
            shared
                .iter()
                .rev()
                .filter(free)
                .map(|it| &short[it.len()..])
                .collect(),
        )
    }
}

/// The items of a module, where they are too many to list. Each has a place.
pub trait Many: Send + Sync + std::panic::RefUnwindSafe + std::fmt::Debug {
    /// No place is past this.
    fn places(&self) -> usize;
    fn place(&self, name: &str) -> Option<usize>;
    /// `None`: the place is empty.
    fn name(&self, place: usize) -> Option<&str>;
    /// The caller's id for the item at the place.
    fn number(&self, place: usize) -> u32;
    /// Whether the name at the place stands for its item at these levels alone ([`Ways::and_at_levels`]).
    fn takes(&self, place: usize, passes: &Passes) -> bool;
}

/// The starts `text.x` for the items `x` of `module`, which pass `passes`.
#[derive(Clone, Debug)]
pub struct Behind {
    pub text: std::sync::Arc<str>,
    pub module: std::sync::Arc<str>,
    pub passes: Passes,
    pub items: std::sync::Arc<dyn Many>,
}

impl Behind {
    /// Each text, with the number of its item.
    pub fn listed(&self) -> impl Iterator<Item = (String, u32)> {
        let (text, items) = (&self.text, &self.items);
        (0..items.places())
            .filter_map(move |k| Some((format!("{text}.{}", items.name(k)?), items.number(k))))
    }

    /// Those of [`Behind::listed`] whose text is one of `texts`, each once.
    pub fn listed_among<'t>(&self, texts: impl Iterator<Item = &'t str>) -> Vec<(String, u32)> {
        let place = |text: &str| {
            let name = text.strip_prefix(&*self.text)?.strip_prefix('.')?;
            self.items.place(name)
        };
        let found =
            texts.filter_map(|text| Some((text.to_string(), self.items.number(place(text)?))));
        let mut found = Vec::from_iter(found);
        found.sort();
        found.dedup();
        found
    }

    pub fn has(&self, number: u32) -> bool {
        let is = |k| self.items.number(k) == number && self.items.name(k).is_some();
        (0..self.items.places()).any(is)
    }
}

impl PartialEq for Behind {
    fn eq(&self, other: &Behind) -> bool {
        (&self.text, &self.module, &self.passes) == (&other.text, &other.module, &other.passes)
            && (std::sync::Arc::ptr_eq(&self.items, &other.items)
                || self.listed().eq(other.listed()))
    }
}

type AtANode = (Vec<Start>, Vec<(Start, Passes)>);
type Listed = (std::sync::Arc<[Start]>, std::sync::Arc<[(Start, Passes)]>);
type Cells<T> = std::sync::OnceLock<Box<[T]>>;

#[derive(Debug)]
struct Unlisted {
    /// by module, each with whether a name that passes levels is a way
    all: Vec<(Behind, bool)>,
    /// by the first of them that has the item, and by its place there, 64 at a time
    met: Vec<Cells<Cells<std::sync::OnceLock<Box<AtANode>>>>>,
    /// [`Ways::listed`]
    listed: std::sync::OnceLock<Listed>,
    some_pass_levels: bool,
}

impl Unlisted {
    fn of(all: Vec<(Behind, bool)>) -> Option<std::sync::Arc<Unlisted>> {
        let (met, listed) = (
            all.iter().map(|_| Cells::new()).collect(),
            Default::default(),
        );
        let some_pass_levels = all.iter().any(|it| it.1 && !it.0.passes.is_empty());
        let it = Unlisted {
            all,
            met,
            listed,
            some_pass_levels,
        };
        (!it.all.is_empty()).then(|| it.into())
    }

    /// Adds the starts for the item at `place` of the `k`th.
    fn add(&self, (k, place): (usize, usize), (starts, applied): &mut AtANode) {
        let (it, may_pass) = &self.all[k];
        let Some(name) = it.items.name(place) else {
            return;
        };
        let start = Start {
            node: format!("{}.{name}", it.module).into(),
            text: format!("{}.{name}", it.text).into(),
            module: false,
        };
        match !it.passes.is_empty() && it.items.takes(place, &it.passes) {
            true => applied.extend(may_pass.then(|| (start, it.passes.clone()))),
            false => starts.push(start),
        }
    }
}

impl PartialEq for Ways {
    fn eq(&self, other: &Ways) -> bool {
        let address = |it: &Ways| it.behind.as_ref().map(std::sync::Arc::as_ptr);
        let alike = match address(self) == address(other) {
            true => (&self.starts, &self.applied) == (&other.starts, &other.applied),
            false => self.listed() == other.listed(),
        };
        alike
            && (&self.covered, &self.taken) == (&other.covered, &other.taken)
            && self.blocks == other.blocks
    }
}

impl Eq for Ways {}

/// Writes `starts` and `taken` alone, so it serves the ways of [`Term::as_it_is_carried`] only. The lists are not shared by address: they are freed
/// while the rest is written, and the address may be another's then.
impl crate::wire::Wire for Ways {
    fn put(&self, to: &mut crate::wire::Out) -> Option<()> {
        self.starts.to_vec().put(to)?;
        self.taken.as_deref().map(<[_]>::to_vec).put(to)
    }

    fn take(from: &mut crate::wire::In<'_>) -> Option<Ways> {
        use crate::wire::Wire;
        let (all, taken): (_, Option<Vec<_>>) = (Ways::new(Wire::take(from)?), Wire::take(from)?);
        let taken = taken.map(Into::into);
        Some(Ways { taken, ..all })
    }
}

/// One text of [`Ways`] for each first name, sorted by that name. It is made when it is first asked for.
#[derive(Clone, Default, Debug)]
struct Firsts(std::sync::Arc<std::sync::OnceLock<Box<[std::sync::Arc<str>]>>>);

impl Ways {
    /// The starts in any order; one that is given twice counts once.
    pub fn new(mut starts: Vec<Start>) -> Ways {
        starts.sort_by(|a, b| (&a.node, Ways::rank(&a.text)).cmp(&(&b.node, Ways::rank(&b.text))));
        starts.dedup();
        Ways {
            leads_down: starts.iter().any(|start| start.module),
            starts: starts.into(),
            covered: Default::default(),
            taken: Default::default(),
            applied: Default::default(),
            firsts: Default::default(),
            behind: None,
            blocks: None,
        }
    }

    /// From now on the text has named blocks, which have `names` too ([`Blocks`]).
    pub fn among_blocks(&mut self, mut names: Vec<(String, bool, bool)>) {
        names.extend(self.blocks.iter().flat_map(|it| &*it.names).cloned());
        names.sort();
        let (names, around) = (names.into(), "".into());
        self.blocks = Some(Blocks { names, around });
    }

    pub fn has_blocks(&self) -> bool {
        self.blocks.is_some()
    }

    /// The names of the blocks that stand in no other named block, sorted.
    pub fn outermost_blocks(&self) -> impl Iterator<Item = &str> {
        let all = self.blocks.iter().flat_map(|it| &*it.names);
        (all.filter_map(|it| it.0.strip_suffix('.'))).filter(|it| !it.contains('.'))
    }

    pub fn is_an_outermost_block(&self, name: &str) -> bool {
        (self.blocks.iter()).any(|it| !it.named(["", name, "."]).is_empty())
    }

    /// From now on the place lies in the named block `path`, `X.Y.`.
    pub fn stand_in(&mut self, path: &str) {
        (self.blocks.iter_mut()).for_each(|it| it.around = path.into());
    }

    /// The paths of the named blocks around the place, the nearest first, and then the empty one.
    pub fn paths_around(&self) -> impl Iterator<Item = &str> + Clone {
        paths_in(self.blocks.as_ref().map_or("", |it| &it.around)).rev()
    }

    /// Whether a named block around the place declares or brings `word`.
    pub fn a_block_takes(&self, word: &str) -> bool {
        let mut named = self.paths_around().filter(|it| !it.is_empty());
        named.any(|path| self.blocks.iter().any(|it| it.takes(path, word)))
    }

    /// Whether `word` is the name of a named block at the place; unless `alone`, also whether a named block around the place has a name so spelled.
    pub fn a_block_has(&self, word: &str, alone: bool) -> bool {
        let has = |it: &Blocks, path: &str| match alone || path.is_empty() {
            true => !it.named([path, word, "."]).is_empty(),
            false => it.has(path, word),
        };
        (self.blocks.iter()).any(|it| self.paths_around().any(|path| has(it, path)))
    }

    /// These ways, with `all` for those that are not listed.
    pub fn and_behind(self, mut all: Vec<Behind>) -> Ways {
        all.sort_by(|a, b| a.module.cmp(&b.module));
        self.but_behind(all.into_iter().map(|it| (it, true)).collect())
    }

    fn but_behind(mut self, all: Vec<(Behind, bool)>) -> Ways {
        (self.behind, self.firsts) = (Unlisted::of(all), Default::default());
        self
    }

    fn all_behind(&self) -> impl Iterator<Item = &(Behind, bool)> {
        self.behind.iter().flat_map(|it| &it.all)
    }

    /// `starts` and `applied` as the fields of those names have them. A start that is there twice counts once.
    fn in_order((starts, mut applied): AtANode) -> Ways {
        applied.sort_by(|a, b| (&a.0.node, &a.0.text).cmp(&(&b.0.node, &b.0.text)));
        applied.dedup();
        Ways::new(starts).and_at_levels(applied)
    }

    /// `starts` and `applied`, with each start made.
    #[allow(clippy::type_complexity)]
    fn listed(&self) -> (&std::sync::Arc<[Start]>, &std::sync::Arc<[(Start, Passes)]>) {
        let Some(behind) = &self.behind else {
            return (&self.starts, &self.applied);
        };
        let (starts, applied) = behind.listed.get_or_init(|| {
            let mut all = (self.starts.to_vec(), self.applied.to_vec());
            for (k, (it, _)) in behind.all.iter().enumerate() {
                (0..it.items.places()).for_each(|place| behind.add((k, place), &mut all));
            }
            let ordered = Ways::in_order(all);
            (ordered.starts, ordered.applied)
        });
        (starts, applied)
    }

    /// All the starts at `node`, if one of them is not listed.
    fn at_a_node_behind(&self, node: &str) -> Option<&AtANode> {
        fn cells<T: Default>(n: usize) -> Box<[T]> {
            std::iter::repeat_with(T::default).take(n).collect()
        }
        let behind = self.behind.as_ref()?;
        let (module, name) = node.rsplit_once('.')?;
        let from = behind.all.partition_point(|it| *it.0.module < *module);
        let places = || {
            let its = (behind.all.iter().enumerate().skip(from))
                .take_while(|(_, it)| *it.0.module == *module);
            its.filter_map(|(k, it)| Some((k, it.0.items.place(name)?)))
        };
        let (k, place) = places().next()?;
        let all = behind.met[k].get_or_init(|| cells(behind.all[k].0.items.places().div_ceil(64)));
        Some(
            all[place / 64].get_or_init(|| cells(64))[place % 64].get_or_init(|| {
                let mut all = (
                    self.listed_to(node).to_vec(),
                    self.listed_at_levels_to(node).to_vec(),
                );
                places().for_each(|it| behind.add(it, &mut all));
                let ordered = Ways::in_order(all);
                Box::new((ordered.starts.to_vec(), ordered.applied.to_vec()))
            }),
        )
    }

    /// These ways with `applied` for the listed names that pass levels to their items, and so write an item only where its first level arguments are those.
    pub fn and_at_levels(mut self, mut applied: Vec<(Start, Passes)>) -> Ways {
        applied.sort_by(|(a, _), (b, _)| {
            (&a.node, Ways::rank(&a.text)).cmp(&(&b.node, Ways::rank(&b.text)))
        });
        self.applied = applied.into();
        let behind = self.all_behind().cloned().collect();
        self.but_behind(behind)
    }

    /// These ways, for a term whose level parameters may be others than the module's own: a name that passes one of those is no way.
    pub fn at_other_parameters(mut self) -> Ways {
        let closed = |it: &Passes| it.levels().iter().flatten().all(|l| l.params_below(0));
        self.applied = (self.applied.iter().filter(|it| closed(&it.1)).cloned()).collect();
        let behind = (self.all_behind()).map(|(it, may)| (it.clone(), *may && closed(&it.passes)));
        let behind = behind.collect();
        self.but_behind(behind)
    }

    /// [`Ways::less`] those whose first name is one of `names`. `None`: there is none such, listed or not. Only the first call goes through the ways to find that out.
    pub fn less_these<'n>(&self, names: impl Iterator<Item = &'n str>) -> Option<Ways> {
        let all = self.firsts.0.get_or_init(|| {
            let all = self
                .starts
                .iter()
                .chain(self.applied.iter().map(|it| &it.0));
            let behind = self.all_behind().map(|it| &it.0.text);
            let mut all = Vec::from_iter(all.map(|start| &start.text).chain(behind).cloned());
            all.sort_unstable_by(|a, b| first_name(a).cmp(first_name(b)));
            all.dedup_by(|a, b| first_name(a) == first_name(b));
            all.into()
        });
        let begins = |name: &&str| (all.binary_search_by(|it| first_name(it).cmp(name))).is_ok();
        let gone = std::collections::BTreeSet::from_iter(names.filter(begins));
        let left = || all.iter().filter(|it| !gone.contains(first_name(it)));
        (!gone.is_empty()).then(|| Ways {
            firsts: Firsts(std::sync::Arc::new(Box::from_iter(left().cloned()).into())),
            ..self.less(&|first| gone.contains(first))
        })
    }

    /// Whether some start may pass levels ([`Self::and_at_levels`]).
    pub(crate) fn some_pass_levels(&self) -> bool {
        !self.applied.is_empty() || self.behind.iter().any(|it| it.some_pass_levels)
    }

    /// The starts that pass levels to the item `node`, the best first.
    pub fn at_levels_to<'s>(
        &'s self,
        node: &str,
    ) -> impl Iterator<Item = &'s (Start, Passes)> + Clone + use<'s> {
        let all = self.at_a_node_behind(node);
        let all = all.map_or_else(|| self.listed_at_levels_to(node), |it| &it.1);
        all.iter().filter(|it| self.holds_here(&it.0))
    }

    /// Whether no named block around the place has taken the start's first name.
    fn holds_here(&self, start: &Start) -> bool {
        !self.a_block_takes(first_name(&start.text))
    }

    fn listed_at_levels_to(&self, node: &str) -> &[(Start, Passes)] {
        let from = self.applied.partition_point(|it| *it.0.node < *node);
        let upto = from + self.applied[from..].partition_point(|it| *it.0.node == *node);
        &self.applied[from..upto]
    }

    /// These ways, of which none is written by one of the texts `covered`. A module's start `List` may be spelled like a type that the header brings too. Behind
    /// it the type's members are read first, so `List.x` is no way to the module's `x` where the type has a member `x`. A text with no dot is a constructor's name that the module shares with its header.
    pub fn but_not(mut self, mut covered: Vec<std::sync::Arc<str>>) -> Ways {
        covered.sort();
        self.covered = covered.into();
        self
    }

    /// These ways and `more`.
    pub fn and(self, mut more: Vec<Start>) -> Ways {
        if more.is_empty() {
            return self;
        }
        more.extend(self.starts.iter().cloned());
        let behind = self.all_behind().cloned().collect();
        let all = Ways {
            covered: self.covered,
            taken: self.taken,
            applied: self.applied,
            blocks: self.blocks,
            ..Ways::new(more)
        };
        all.but_behind(behind)
    }

    /// These ways, for a host's term in which the names `taken` mean something else: an own item whose short name begins with one of them is not written by that name.
    pub fn but_no_own_item_by(mut self, mut taken: Vec<std::sync::Arc<str>>) -> Ways {
        taken.sort();
        self.taken = Some(taken.into());
        self
    }

    /// Whether how an own item is written can hang on these ways. It holds in every host's term.
    pub fn bear_on_own_items(&self) -> bool {
        self.taken.is_some()
    }

    /// Whether one of the starts is a module's, so that it matters where an item's module ends in its whole name ([`Home::ways_to`]).
    pub fn leads_down(&self) -> bool {
        self.leads_down
    }

    /// Of two texts for one thing the better is the one of fewer names, then of fewer characters, then the first in the order of the texts.
    pub fn rank(text: &str) -> (usize, usize, &str) {
        (text.split('.').count(), text.chars().count(), text)
    }

    /// The starts at the node `node`, the best first.
    pub fn to<'s>(&'s self, node: &str) -> impl Iterator<Item = &'s Start> + use<'s> {
        let all = self.at_a_node_behind(node);
        let all = all.map_or_else(|| self.listed_to(node), |it| &it.0);
        all.iter().filter(|it| self.holds_here(it))
    }

    fn listed_to(&self, node: &str) -> &[Start] {
        let from = self.starts.partition_point(|start| *start.node < *node);
        let upto = from + self.starts[from..].partition_point(|start| *start.node == *node);
        &self.starts[from..upto]
    }

    /// By node, all but those of [`Ways::and_behind`], each of which has a dot.
    pub fn starts(&self) -> impl Iterator<Item = &Start> {
        self.starts.iter().filter(|it| self.holds_here(it))
    }

    /// The starts for whose first name `hidden` answers no: the ways that are left where the other first names are bound anew.
    pub fn less(&self, hidden: &dyn Fn(&str) -> bool) -> Ways {
        let live = |start: &&Start| !hidden(first_name(&start.text));
        // (what is left is in order)
        let starts: std::sync::Arc<[Start]> = self.starts.iter().filter(live).cloned().collect();
        let behind = (self.all_behind()).filter(|it| !hidden(first_name(&it.0.text)));
        Ways {
            behind: Unlisted::of(behind.cloned().collect()),
            leads_down: starts.iter().any(|start| start.module),
            starts,
            covered: self.covered.clone(),
            taken: self.taken.clone(),
            applied: (self.applied.iter().filter(|it| live(&&it.0)).cloned()).collect(),
            firsts: Default::default(),
            blocks: self.blocks.clone(),
        }
    }
}

/// The first name of a dotted text, through which the text is read.
pub fn first_name(text: &str) -> &str {
    text.split_once('.').map_or(text, |(first, _)| first)
}

/// Whether `rest`, what stands behind a dot of a kernel name, begins with a segment that antt made, as `f.@where.g` and `f.@1` go on from `f`: then what stands before that dot is
/// not the item's module. (A symbol does stand behind its module's name.)
fn goes_on_as_a_helper(rest: &str) -> bool {
    use crate::names::{Made, made_first};
    !matches!(made_first(rest), None | Some(Made::Symbol(_)))
}

/// The beginnings of the kernel name `whole` that may be the name of the item's module, the longest first: the first that is a module's name is it. A definition may be spelled like a child
/// of its module, and its helpers are not the child's.
pub fn may_be_its_module(whole: &str) -> impl Iterator<Item = &str> {
    (whole.rmatch_indices('.'))
        .filter(|(dot, _)| !goes_on_as_a_helper(&whole[dot + 1..]))
        .map(|(dot, _)| &whole[..dot])
}

/// How a use of an item is written ([`Ref::written`]). It is settled where the term is copied, since it hangs on the names in view there.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Spelling {
    /// by [`Ref::name`], with `@k` behind it where `k` nearer names of that spelling hide it ([`Ref::past`]): the term was copied for no
    /// module, or no shorter text stands for the item in the module
    ByName,
    /// by its whole name from this byte on: an own item of the module, by its own name
    From(u32),
    /// by this text, which stands for the item itself ([`Start::text`])
    As(std::sync::Arc<str>),
    /// by this text, which stands for a node above the item, a dot, and the item's whole name from this byte on: `Q` and `S.x`
    Behind(std::sync::Arc<str>, u32),
    /// by its whole name, with no mark: shorter texts stand for it in the module, and none can be written at the place. A nearer name
    /// hides each, or the place lies inside the blocks that the item was declared under, where its own name means something else
    Whole,
    /// by this text: the whole path of a module that passes the item on, a dot, and the item's name there, `face.S.x` for `home.A.x`; or a path that goes on from
    /// such a module through rows that denote modules, `face.S.A.x`. No shorter text can be written at the place, and no path leads from there to the item's own module
    /// ([`crate::copy::Copier::knowing_what_lies_out_of_reach`]). It is read through its first name, a library's, as a whole name is
    Through(std::sync::Arc<str>),
    /// by the last name of this path, which a `use` line would bring, with the fixity that it would have ([`crate::copy::Copier::supposing_use_lines`])
    Used(std::sync::Arc<str>, Option<Fixity>),
    /// in a mark, `‹out of reach home.A.x›`: no path leads to the item's module, and no module that the file reaches and could name passes the item or that module on, but by
    /// these paths, which give arguments
    OutOfReach(std::sync::Arc<[Applying]>),
}

impl Home {
    /// An item's name as it is written inside the module: one of the module's own items loses the prefix. A name
    /// under one of the prefixes in `beneath` is another module's, and stays whole. So does a helper of a definition that is spelled like this module.
    pub fn short<'s>(&self, name: &'s str) -> &'s str {
        let under = |b: &std::sync::Arc<str>| {
            (name.strip_prefix(&**b)).is_some_and(|rest| !goes_on_as_a_helper(rest))
        };
        match name.strip_prefix(&*self.prefix) {
            Some(short) if !goes_on_as_a_helper(short) && !self.beneath.iter().any(under) => short,
            _ => name,
        }
    }

    /// [`Home::short`] of an own item, if that is a way to write it: not where a host's term has another name for it, or means something else by this one.
    /// Before it, what is left without the named blocks around the place; and none that a nearer block hides.
    fn bare<'s>(&self, name: &'s str) -> impl Iterator<Item = &'s str> + use<'s> {
        let short = self.short(name);
        let all = self.ways.taken.as_deref().unwrap_or_default();
        let taken = |first: &str| all.binary_search_by(|it| (**it).cmp(first)).is_ok();
        let own = short.len() < name.len()
            && !taken(first_name(short))
            && self.ways.to(name).all(|start| start.module);
        let (one, many) = match self.ways.blocks.as_ref().filter(|_| own) {
            Some(blocks) => (None, self.in_blocks(blocks, short).unwrap_or_default()),
            None => (own.then_some(short), Vec::new()),
        };
        one.into_iter().chain(many)
    }

    /// Whether `name` is an own item whose short name must not be written here.
    pub(crate) fn is_own_and_not_bare(&self, name: &str) -> bool {
        self.short(name).len() < name.len() && self.bare(name).next().is_none()
    }

    /// [`Home::short`], less the named blocks around an own item's declaration.
    pub fn in_its_block<'s>(&self, name: &'s str) -> &'s str {
        let short = self.short(name);
        let own = (self.ways.blocks.as_ref()).filter(|_| short.len() < name.len());
        &short[own.map_or(0, |it| it.down_to(short).last().map_or(0, |it| it.len()))..]
    }

    /// Whether `name` is an own item that a named block keeps from the place: it, or a block on the way to it, is not `pub`, or a member covers it.
    pub fn a_block_keeps(&self, name: &str) -> bool {
        let (blocks, short) = (self.ways.blocks.as_ref(), self.short(name));
        blocks.is_some_and(|it| short.len() < name.len() && self.in_blocks(it, short).is_none())
    }

    /// [`Blocks::own`], less what a member covers of a type that is spelled like a block.
    fn in_blocks<'s>(&self, blocks: &Blocks, short: &'s str) -> Option<Vec<&'s str>> {
        let free = |it: &str| (self.ways.covered.binary_search_by(|c| (**c).cmp(it))).is_err();
        let mut all = blocks.own(short)?;
        let had = all.len();
        all.retain(|it| !it.contains('.') || free(it));
        (had == all.len() || !all.is_empty()).then_some(all)
    }

    /// Every way to write the item `name` in the module otherwise than whole, the best first. `own`: the byte at which the name that the item was
    /// declared under begins in `name`, so that what stands before it is its module's name; `None` for an item that was declared under no
    /// name, which antt made.
    ///
    /// The walk goes from the item's node up the tree of whole names. At the item's node stand the starts that the header gives for the item
    /// itself. At its module's node, and at each module's above that, stand the starts for those modules, and behind such a start's text
    /// comes what is left of the whole name: `x` at `lib.M.S.x`, `S.x` at `lib.M.S`, `Q.S.x` at `lib.M` after `use lib.M as Q`. An own item of
    /// the module has its own name, unless a host's term has another name for it or means something else by that one.
    pub fn ways_to(&self, name: &str, own: Option<u32>) -> Vec<Spelling> {
        let bare = (self.bare(name)).map(|it| Spelling::From((name.len() - it.len()) as u32));
        if self.ways.starts.is_empty() && self.ways.behind.is_none() {
            return bare.collect();
        }
        let at_it = (self.ways.to(name).filter(|start| !start.module))
            .map(|start| Spelling::As(start.text.clone()));
        // (Not through the module's own name, for an own item or an item of a module beneath: a path is read as the module's own only from the roots.)
        let beneath = match name.starts_with(&*self.prefix) {
            true => self.prefix.len(),
            false => 0,
        };
        let above = (name.rmatch_indices('.'))
            .filter(|(dot, _)| *dot >= beneath && own.is_some_and(|own| *dot < own as usize))
            .flat_map(|(dot, _)| {
                (self.ways.to(&name[..dot]).filter(|start| start.module))
                    .map(move |start| Spelling::Behind(start.text.clone(), dot as u32 + 1))
            })
            .filter(|way| {
                let text = way.text(name);
                (self.ways.covered.binary_search_by(|c| (**c).cmp(&*text))).is_err()
            });
        let mut ways: Vec<Spelling> = at_it.chain(bare).chain(above).collect();
        ways.sort_by(|a, b| {
            let (a, b) = (a.text(name), b.text(name));
            Ways::rank(&a).cmp(&Ways::rank(&b))
        });
        // (a row of a qualifier's own module has a start of its own too, of the same text)
        ways.dedup_by(|a, b| a.text(name) == b.text(name));
        ways
    }

    /// [`Home::short`], and an item that the header brings is written in the best way that the header gives for the item itself: by the name that a line
    /// brings it under, or behind its module's qualifier. It is how the item is written at the module's top level, except for an item of a module below a
    /// qualifier's, which only [`Home::ways_to`] knows a way for.
    /// What it gives is `name` itself only if the name is written whole.
    pub fn written<'s>(&'s self, name: &'s str) -> &'s str {
        self.texts(name).next().unwrap_or(name)
    }

    /// The ways to write `name` in this module other than its whole name, the best first: the header's ways for the item itself, then an own item's
    /// name without the module's prefix, where that is a way. Empty if only the whole name will do. It is for whoever asks with a name alone, has a test of their own
    /// for what hides a text at a place, and wants the first text that passes it. ([`Home::written_where`] has the copier's test, and knows the
    /// ways that go down from a module's start too.)
    pub fn texts<'s>(&'s self, name: &'s str) -> impl Iterator<Item = &'s str> {
        let own = self.bare(name);
        let for_it = self.ways.to(name).filter(|start| !start.module);
        for_it.map(|start| &*start.text).chain(own)
    }

    /// The names that pass something to the data type `name`. They pass nothing to a constructor, so any of them can stand before one, `T.c`.
    pub fn texts_before_a_constructor<'s>(
        &'s self,
        name: &str,
    ) -> impl Iterator<Item = &'s str> + use<'s> {
        self.ways.at_levels_to(name).map(|it| &*it.0.text)
    }

    /// How the item `name` is written at a place where `hidden` says of a spelling how many nearer names have it: in the best way that
    /// nothing hides ([`Home::ways_to`], which says what `own` is). A way is hidden by what is spelled like it, or like its first name. With
    /// it: 0 if a way is free or there is none, else how many names hide the best.
    pub fn written_where(
        &self,
        name: &str,
        own: Option<u32>,
        hidden: &dyn Fn(&str) -> usize,
    ) -> (Spelling, usize) {
        Self::first_free(&self.ways_to(name, own), name, hidden)
    }

    /// [`Home::written_where`], given [`Home::ways_to`].
    pub(crate) fn first_free(
        ways: &[Spelling],
        name: &str,
        hidden: &dyn Fn(&str) -> usize,
    ) -> (Spelling, usize) {
        let hiding = |text: &str| match first_name(text) {
            first if first.len() < text.len() => hidden(text) + hidden(first),
            _ => hidden(text),
        };
        let mut past = None;
        for way in ways {
            let hiders = hiding(&way.text(name));
            if hiders == 0 {
                return (way.clone(), 0);
            }
            past.get_or_insert(hiders);
        }
        match past {
            Some(past) => (Spelling::Whole, past),
            None => (Spelling::ByName, 0),
        }
    }

    /// Whether the last part of the whole name `name` is a name that the module's constructors share with constructors of its header ([`Ways::but_not`]),
    /// or those of a named block around the place with what has that name further out.
    pub fn shares_with_the_header(&self, name: &str) -> bool {
        let last = name.rsplit('.').next().unwrap_or(name);
        let in_a_block = |it: &Blocks| {
            let all = paths_in(&it.around).filter(|path| it.has(path, last));
            let constructor = |path| it.named([path, last, ""]).iter().any(|it| it.2);
            all.skip(1).any(constructor)
        };
        (self.ways.covered.binary_search_by(|c| (**c).cmp(last))).is_ok()
            || self.ways.blocks.as_ref().is_some_and(in_a_block)
    }

    /// Whether the item of that whole name is one of [`Home::operators`].
    pub fn in_operator_form(&self, name: &str) -> bool {
        self.operators.binary_search_by(|o| (**o).cmp(name)).is_ok()
    }

    /// Whether `word`, written bare below the header, is read as the beginning of a use of imported syntax.
    pub fn opens_syntax(&self, word: &str) -> bool {
        self.openers.iter().any(|it| word.starts_with(it))
    }

    /// Escapes the first atom of the name that `out` holds from the byte `from` on, if [`Home::opens_syntax`] says yes of it: `«⟦x»` is read as a name.
    fn escape_an_opener(&self, out: &mut String, from: usize) {
        if self.opens_syntax(&out[from..]) {
            let atom = out[from..].find(['.', crate::atoms::HOLE]);
            let to = atom.map_or(out.len(), |len| from + len);
            out.insert(to, crate::atoms::ESCAPE_CLOSE);
            out.insert(from, crate::atoms::ESCAPE_OPEN);
        }
    }

    /// The fixity of the item of that whole name, if it is one of [`Home::fixities`].
    pub fn fixity(&self, name: &str) -> Option<Fixity> {
        let at = self.fixities.binary_search_by(|(o, _)| (**o).cmp(name));
        Some(self.fixities[at.ok()?].1)
    }
}

pub mod trial;

/// A node of a [`Term`]. Of two, the one made later is the greater.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct NodeId(pub(crate) u32);

/// A core term copied out of the arena. It holds no handle into a session.
#[derive(Clone, PartialEq, Eq)]
pub struct Term {
    nodes: Vec<Node>,
    root: NodeId,
    /// the most bytes a display of this term should hold (`Copier::with_output_cap`)
    cap: Option<usize>,
    home: Home,
    /// The nodes of which [`Syntax::Surface`] leaves something out, in order. A head: its level arguments, which the rest of the text
    /// determines. A [`Node::PathCon`]: its
    /// level arguments, and a [`Node::App`] of it to a parameter of its data type: that argument. The type that is expected
    /// of the constructor gives those. The outermost [`Node::ExtLam`] of a run, and the one at which the body of an
    /// `elim`'s case begins within a run: that its binders are dimensions of an extension type, which the expected
    /// type gives too. A [`Node::Con`] of a shared
    /// spelling: its data type, likewise. A [`Node::SubTy`]: its cofibration, which the faces of its system
    /// say again, cut down to it where they are wider. A [`Node::App`] to a face's proof: that proof. A [`Node::App`] to a [`Node::Implicit`] that no text at the
    /// place can write: that argument. A [`Node::LamP`]: its face, which the expected type
    /// gives; without the mark it is written as a system of one row. A [`Node::InS`] and a [`Node::OutS`]: all but what stands under it. A [`Node::Proj`]: its label, that of a record's parent, which antt puts back
    /// when it reads the label after it (`Copier::knowing_the_parents`). A [`Node::HCom`]: its type, which the expected type gives.
    /// A [`Node::TCoe`]: its indices, which are those of its term's type, and the term's text fixes
    /// that. A [`Node::Box`] and a [`Node::Cap`]: the parts of the composite type, which the expected type gives, or the
    /// type of what the cap is taken of. A [`Node::Let`] of a variable, directly under a [`Node::Lam`]: all but its type `A` and its body `u`. It is
    /// `let _ : A = x in u` with `x` the λ's variable, which antt's elaborator makes of `λ (x : A). u` in a definition's body, and it is written so again.
    /// Any other [`Node::Let`]: all but its body ([`without_the_lets_that_show_no_variable`]). A [`Node::Rec`]: the fields that it keeps from the
    /// value that it is [`built_from`], as in `record r { f = e }`.
    quiet: Vec<NodeId>,
    /// Of the [`Node::Con`]s of a shared spelling, in order: those that are written by the short name of the reader's own module where that word is a part of the name of an
    /// operator in scope, each with that name. Each is in `quiet` too, and while it is, [`Syntax::Surface`] writes the name in parentheses, `(x)`.
    own_names: Vec<(NodeId, Ref)>,
    /// The applications of an eliminator up to its scrutinee that [`Syntax::Surface`] writes as one writes an `elim` with its motive, in the order
    /// of their nodes.
    elims: Vec<(NodeId, std::sync::Arc<ElimShape>)>,
    /// The applications of operators that [`Syntax::Surface`] writes in operator form, `a + b`, in order: the outermost
    /// [`Node::App`] of the spine, or the [`Node::Con`]. Each with what decides the parentheses around it.
    infix: Vec<(NodeId, Operator)>,
    /// The [`Node::Proj`]s that [`Syntax::Surface`] writes by a name that an `open` line gave the field, each with that name, in
    /// order. Among them, in the same order, each [`Node::Var`] and [`Node::Sibling`] that is an operator of the blocks around the
    /// place, with its own name: only an application in operator form asks for those.
    opened: Vec<(NodeId, std::sync::Arc<str>)>,
    /// Each `vin` and `vproj`, and each `tcoe` that holds its term's type, in order, with a name that no variable in view and no level parameter has.
    /// The kernel's form of a `vin` or a `vproj` carries the V type's parts, and that of a `tcoe` its term's indices, for which the surface's form has no
    /// place. Where the node is not in `quiet`, [`Syntax::Surface`] writes them in the type of a `let` of that name.
    /// Likewise each `box` and `cap`, with the parts of its composite type, and each `hcom`, with its type. (An `hcom` is not in `quiet` where antt
    /// synthesizes a type, as for an `elim`'s scrutinee, nor where a metavariable or a cut stands in its type.)
    lets: Vec<(NodeId, std::sync::Arc<str>)>,
    /// The [`Node::Lam`]s that stand at an implicit position of a declared telescope by which antt reads the text, each with the position's
    /// name, in order (`Copier::term_read_by_a_signature`). [`Syntax::Surface`] writes such a binder in the position's brackets.
    implicit_binders: Vec<(NodeId, ImplicitName)>,
    /// The `cap`s, `V`s, `vin`s, `vproj`s, `∧`s and `∨`s (and the systems whose faces get a `∧`), in order, at which the bare word means something else than the prelude's: [`Syntax::Surface`] writes `Prim.cap` there, or, if so marked, `package.Prim.cap`.
    behind_prim: Vec<(NodeId, bool)>,
    /// The systems, in order, whose faces are wider than the cofibration of the subtype that they belong to, each with that cofibration. [`Syntax::Surface`] cuts each face down to it.
    wider_faces: Vec<(NodeId, NodeId)>,
    /// The fields that are private to another module, in order: the [`Node::Proj`] or [`Node::Rec`], the field's place in it, and the mark that is written for its label.
    marked_fields: Vec<(NodeId, u32, Ref)>,
    /// [`Term::has_a_field_of_no_known_record`]
    untold_field: bool,
    /// [`Term::stands_in_a_face`]'s nodes, in order
    in_faces: Vec<NodeId>,
    /// The variables and definitions under a projection, in order, whose name is read as the value's also before a dot (`Copier::knowing_what_is_no_value_before_a_dot`).
    values: Vec<NodeId>,
    /// the [`Node::Var`]s that are variables of the context, in order, each with its level
    of_the_context: Vec<(NodeId, u32)>,
    /// the names that a host has put behind theirs, or behind a name in `opened`, where the term is shown: `x.old`
    lent: Vec<std::sync::Arc<str>>,
    /// [`Term::plain`], if it is another
    plain: Option<Box<Term>>,
    /// `plain` shows the same calls
    plain_has_its_calls: bool,
    /// [`Self::supposes_a_line`]
    supposes_a_line: bool,
    /// the calls that are stuck eliminators in the term, on a variable or on a field or an application of one, and mention no variable that the
    /// term binds itself, each with its head and the argument that the function matches on
    calls_read: Vec<[NodeId; 3]>,
}

impl Term {
    /// The most bytes that a display of this term should hold, if its copier was told ([`crate::copy::Copier::with_output_cap`]).
    pub fn cap(&self) -> Option<usize> {
        self.cap
    }

    /// This capped copy, for a sentence that shows only how the term begins. Its text runs to where the copy stopped, and leaves out what the whole text would leave out.
    #[must_use]
    pub fn as_a_beginning(mut self) -> Term {
        self.cap = None;
        if let Some(plain) = &mut self.plain {
            plain.cap = None;
        }
        self
    }

    pub(crate) fn new(nodes: Vec<Node>, root: NodeId, cap: Option<usize>, home: Home) -> Term {
        Term {
            nodes,
            root,
            cap,
            home,
            quiet: Vec::new(),
            own_names: Vec::new(),
            elims: Vec::new(),
            infix: Vec::new(),
            opened: Vec::new(),
            lets: Vec::new(),
            implicit_binders: Vec::new(),
            behind_prim: Vec::new(),
            wider_faces: Vec::new(),
            marked_fields: Vec::new(),
            untold_field: false,
            in_faces: Vec::new(),
            values: Vec::new(),
            of_the_context: Vec::new(),
            lent: Vec::new(),
            plain: None,
            plain_has_its_calls: false,
            supposes_a_line: false,
            calls_read: Vec::new(),
        }
    }

    pub(crate) fn with_nodes_in_faces(mut self, nodes: Vec<NodeId>) -> Term {
        self.in_faces = nodes;
        self
    }

    pub(crate) fn with_the_contexts_variables(mut self, nodes: Vec<(NodeId, u32)>) -> Term {
        self.of_the_context = nodes;
        self
    }

    pub(crate) fn with_what_takes_a_dot(
        mut self,
        values: Vec<NodeId>,
        lent: Vec<std::sync::Arc<str>>,
    ) -> Term {
        (self.values, self.lent) = (values, lent);
        self
    }

    /// Whether the node `id`, a composition, stands in a face of a path constructor's boundary, in the text of the constructor's own declaration
    /// ([`crate::copy::Copier::for_the_text_of_a_data_declaration`]). antt reads a face by a grammar of its own, which has `hcom r s cap [ … ]` and no `let`
    /// (docs/kernel/hits.md, "Faces"). So there a composition is written without its type, in full too ([`Self::is_read_in_one_spelling`]). What stands in a
    /// constructor's other fields is a term like any other.
    fn stands_in_a_face(&self, id: NodeId) -> bool {
        self.in_faces.binary_search(&id).is_ok()
    }

    pub(crate) fn with_the_calls_read(mut self, calls: Vec<[NodeId; 3]>) -> Term {
        self.calls_read = calls;
        self
    }

    /// Of the calls that this shows, that are stuck eliminators in the term and that mention no variable that it binds itself, those that are stuck
    /// on a variable or a definition, or on a field or an application of one: the call, the function, and what it is stuck on, each as `print` gives it, in the
    /// order in which they are shown. (A call that is stuck on another stuck eliminator waits for what that one waits for.) Nothing is made of a call until
    /// it is asked for, and one copy of the term serves them all, of which only the root moves: a long print shows thousands of calls. The call is cut at
    /// `most` bytes; `None` stands for one that is not `wanted`.
    pub fn calls_that_wait<'t, R>(
        &'t self,
        (most, wanted): (usize, impl Fn(&R) -> bool + 't),
        print: impl Fn(&Term) -> R + 't,
    ) -> impl Iterator<Item = Option<[R; 3]>> + 't {
        let mut part: Option<Term> = None;
        self.calls_read.iter().map(move |&[call, function, on]| {
            let part = part.get_or_insert_with(|| Term {
                plain: None,
                calls_read: Vec::new(),
                ..self.clone()
            });
            let mut print = |root, cap| {
                (part.root, part.cap) = (root, cap);
                print(part)
            };
            let call = Some(print(call, Some(most))).filter(&wanted)?;
            Some([call, print(function, self.cap), print(on, self.cap)])
        })
    }

    /// `calls`: this copy shows a call that was read. `used`: it has a [`Spelling::Used`].
    pub(crate) fn beside_the_plain(mut self, plain: Term, (calls, used): (bool, bool)) -> Term {
        assert!(
            plain.plain.is_none(),
            "a copy that shows calls was handed over as another copy's plain copy"
        );
        self.plain = Some(Box::new(plain));
        (self.plain_has_its_calls, self.supposes_a_line) = (!calls, used);
        self
    }

    /// This copy, shown in the place of `stated`, a copy of a term that converts with this one's. Read plainly ([`Self::plain`]) it is `stated` still.
    #[must_use]
    pub fn in_the_place_of(mut self, stated: &Term) -> Term {
        self.plain = Some(Box::new(stated.plain().clone()));
        self.plain_has_its_calls = false;
        self
    }

    /// Whether some call that this shows is a stuck eliminator or a constructor in the term (`Copier::showing_calls`), or this is shown [`Self::in_the_place_of`] another.
    pub fn shows_a_call_that_was_read(&self) -> bool {
        self.plain.is_some() && !self.plain_has_its_calls
    }

    /// Whether a name in it is written as if a `use` line brought it ([`Spelling::Used`]). Known only of a copy that has a plain one beside it.
    pub fn supposes_a_line(&self) -> bool {
        self.supposes_a_line
    }

    /// Whether [`Self::plain`] is another copy.
    pub fn reads_otherwise_plainly(&self) -> bool {
        self.plain.is_some()
    }

    /// The same term with each eliminator shown as the eliminator that it is: the copy that is made where no call is shown at all, and no `use` line is supposed. It is this
    /// copy itself unless [`Self::reads_otherwise_plainly`]. For whoever reads the print in the term's stead, to choose words by what the
    /// term HOLDS: whether it holds an elimination, which names it mentions, whether two terms are one. A string that antt makes of a term to
    /// build words of is made of this too, and a reader may see that string.
    pub fn plain(&self) -> &Term {
        self.plain.as_deref().unwrap_or(self)
    }

    pub(crate) fn with_elims(mut self, elims: Vec<(NodeId, std::sync::Arc<ElimShape>)>) -> Term {
        self.elims = elims;
        self
    }

    pub(crate) fn with_quiet_nodes(mut self, nodes: Vec<NodeId>) -> Term {
        self.quiet = nodes;
        self
    }

    pub(crate) fn with_own_names(mut self, names: Vec<(NodeId, Ref)>) -> Term {
        self.own_names = names;
        self
    }

    pub(crate) fn with_infix_nodes(mut self, nodes: Vec<(NodeId, Operator)>) -> Term {
        self.infix = nodes;
        self
    }

    pub(crate) fn with_lets(mut self, lets: Vec<(NodeId, std::sync::Arc<str>)>) -> Term {
        self.lets = lets;
        self
    }

    pub(crate) fn with_wider_faces(mut self, systems: Vec<(NodeId, NodeId)>) -> Term {
        self.wider_faces = systems;
        self
    }

    pub(crate) fn with_marked_fields(
        mut self,
        fields: Vec<(NodeId, u32, Ref)>,
        untold: bool,
    ) -> Term {
        (self.marked_fields, self.untold_field) = (fields, untold);
        self
    }

    /// Whether a copier that marks private fields met one whose record the declared types did not tell. It has no mark, and may be private all the same.
    pub fn has_a_field_of_no_known_record(&self) -> bool {
        self.untold_field
    }

    /// The fields of `id`, a projection or a record value, that no text can write where the term is shown: each with its place in the node, and its whole name in a mark.
    pub fn marked_fields(&self, id: NodeId) -> impl Iterator<Item = (usize, &Ref)> {
        let from = self.marked_fields.partition_point(|it| it.0 < id);
        let its = self.marked_fields[from..].iter();
        (its.take_while(move |it| it.0 == id)).map(|(_, k, mark)| (*k as usize, mark))
    }

    /// Whether the surface language writes `id` as a tuple, `(a, b)`, which has no place for a mark.
    fn is_a_tuple(&self, id: NodeId) -> bool {
        matches!(self.node(id), Node::Rec(fields) if is_a_tuple(fields))
            && self.marked_fields(id).next().is_none()
    }

    pub(crate) fn with_words_behind_prim(mut self, mut nodes: Vec<(NodeId, bool)>) -> Term {
        nodes.sort_unstable();
        self.behind_prim = nodes;
        self
    }

    /// [`Self::lets`]'s name for `id`, for a reader of the surface syntax.
    fn let_name(&self, syntax: Syntax, id: NodeId) -> Option<&std::sync::Arc<str>> {
        if syntax != Syntax::Surface {
            return None;
        }
        let at = self.lets.binary_search_by_key(&id, |(id, _)| *id).ok()?;
        Some(&self.lets[at].1)
    }

    pub(crate) fn with_implicit_binders(mut self, binders: Vec<(NodeId, ImplicitName)>) -> Term {
        self.implicit_binders = binders;
        self
    }

    /// If the λ `id` stands at an implicit position of a declared telescope by which antt reads the text: that position's name. For a position
    /// named `x`, the surface language binds `y` by `{x = y}`, or `{x}` for `{x = x}`, and takes a plain binder for the next explicit position.
    pub fn implicit_position(&self, id: NodeId) -> Option<&ImplicitName> {
        let at = self
            .implicit_binders
            .binary_search_by_key(&id, |(id, _)| *id);
        Some(&self.implicit_binders[at.ok()?].1)
    }

    pub(crate) fn with_opened_names(mut self, names: Vec<(NodeId, std::sync::Arc<str>)>) -> Term {
        self.opened = names;
        self
    }

    /// The name by which `syntax` writes the projection `id`, if it writes it by one; or the name of the blocks' own operator `id`.
    fn opened_as(&self, syntax: Syntax, id: NodeId) -> Option<&str> {
        if syntax != Syntax::Surface {
            return None;
        }
        let at = self.opened.binary_search_by_key(&id, |(node, _)| *node);
        Some(&self.opened[at.ok()?].1)
    }

    fn is_infix(&self, syntax: Syntax, id: NodeId) -> bool {
        self.operator(syntax, id).is_some()
    }

    /// The operator that the node `id` is an application of, if that is written in operator form.
    fn operator(&self, syntax: Syntax, id: NodeId) -> Option<Operator> {
        if syntax != Syntax::Surface {
            return None;
        }
        let at = self.infix.binary_search_by_key(&id, |(node, _)| *node);
        Some(self.infix[at.ok()?].1)
    }

    /// If [`Syntax::Surface`] writes the application `id` as an `elim`: its parts. (The copier notes none in a copy whose room was used up, so
    /// each part is what the shape says. Should one not be, the answer is `None`, and the kernel's form is written.)
    fn elim_written(&self, syntax: Syntax, id: NodeId) -> Option<ElimWritten<'_>> {
        if syntax != Syntax::Surface {
            return None;
        }
        let at = self.elims.binary_search_by_key(&id, |(id, _)| *id).ok()?;
        let shape = &*self.elims[at].1;
        let (mut args, mut head) = (Vec::new(), id);
        while let Node::App(f, u) = self.node(head) {
            args.push(*u);
            head = *f;
        }
        args.reverse();
        let methods = shape.parameters + shape.motives;
        if !matches!(self.node(head), Node::Elim(..))
            || args.len() != methods + shape.cases.len() + shape.indices + 1
        {
            return None;
        }
        let mut cases = Vec::with_capacity(shape.cases.len());
        for (k, case) in shape.written_cases() {
            let (mut names, mut body) = (Vec::with_capacity(case.binders.len()), args[methods + k]);
            for binder in &case.binders {
                if let CaseBinder::Applied(x) = binder {
                    names.push(&**x);
                    continue;
                }
                let (x, under) = match (binder, self.node(body)) {
                    (CaseBinder::Dimension, Node::ExtLam(x, b)) => (x, b),
                    (CaseBinder::Dimension, _) => return None,
                    (_, Node::Lam(x, b)) => (x, b),
                    _ => return None,
                };
                names.push(&**x);
                body = *under;
            }
            cases.push((case, names, body));
        }
        let motives = match &shape.alone {
            Some((own, _)) => vec![*args.get(shape.parameters + own)?],
            None => args[shape.parameters..methods].to_vec(),
        };
        Some(ElimWritten {
            motives,
            cases,
            scrutinee: *args.last()?,
        })
    }

    fn is_quiet(&self, syntax: Syntax, id: NodeId) -> bool {
        syntax == Syntax::Surface && self.quiet.binary_search(&id).is_ok()
    }

    /// The own name of the constructor at `id`, if that is one of `own_names`.
    fn own_name(&self, id: NodeId) -> Option<&Ref> {
        let at = self
            .own_names
            .binary_search_by_key(&id, |(id, _)| *id)
            .ok()?;
        Some(&self.own_names[at].1)
    }

    /// The module that the term was copied for. Every item's name in the term is whole. A binder may be spelled
    /// like the short name of one of the module's items ([`Home::short`]), and then hides it: [`Ref::past`].
    /// Of a term that was read back from bytes, the ways have only what a display asks for.
    pub fn home(&self) -> &Home {
        &self.home
    }

    pub fn root(&self) -> NodeId {
        self.root
    }

    pub fn node(&self, id: NodeId) -> &Node {
        &self.nodes[id.0 as usize]
    }

    /// Every node of the term, in no order that means anything.
    pub fn nodes(&self) -> impl Iterator<Item = &Node> {
        self.nodes.iter()
    }

    /// Whether the mark in `quiet` on the node `id` stays where antt prints in full. It stays on a form that the surface language reads in one spelling
    /// alone, the one that the mark chooses: `λ i. t` for an abstraction over dimensions, `A [ φ ↦ u ]` for a subtype, `push a i` for a path constructor, without
    /// its type's levels and parameters, `λ (x : A). u` for a binder's annotation, and nothing at all for a face's proof, its binder, a binder at `{_ : A}`, `in_s` and `out_s`. (An
    /// application is marked only for a face's proof, a path constructor's parameter or an implicit argument that no text can write, and a `let` only for such an annotation.) Without the mark a form
    /// would be written that antt refuses when it is pasted.
    /// So too on a composition in a face of a boundary, where its type could only be written in a `let` ([`Self::stands_in_a_face`]).
    fn is_read_in_one_spelling(&self, id: NodeId) -> bool {
        match self.node(id) {
            Node::ExtLam(..)
            | Node::Lam(..)
            | Node::LamP(..)
            | Node::SubTy(..)
            | Node::InS(_)
            | Node::OutS(_)
            | Node::PathCon(..)
            | Node::App(..)
            | Node::Let(..) => true,
            Node::HCom(..) => self.stands_in_a_face(id),
            _ => false,
        }
    }

    /// The term with nothing marked as left out that the surface language can write (implicit arguments, and the nodes in `quiet` but for those of
    /// [`Self::is_read_in_one_spelling`]), nothing in operator form and no projection under an opened name, so that [`Syntax::Surface`] writes them all,
    /// operators prefix. An `elim` stays as one writes it, for the same reason as those nodes. For two texts that are held against
    /// each other where one is cut: a cut may take away the argument that tells,
    /// and the leaf in which a text is cut is written so ([`Leaves`]). A term that is shown because it did not pass its check has
    /// [`Self::in_full_with_whole_operators_kept`].
    #[must_use]
    pub fn with_every_implicit_written(&self) -> Term {
        let mut term = self.clone();
        term.write_paths_in_full(0..self.nodes.len());
        for node in &mut term.nodes {
            if let Node::Implicit(_, _, told) = node {
                *told = false;
            }
        }
        term.quiet.retain(|id| self.is_read_in_one_spelling(*id));
        term.infix.clear();
        term.opened.clear();
        term.plain = (self.plain.as_ref()).map(|p| Box::new(p.with_every_implicit_written()));
        term
    }

    /// Puts `Path A a b` for each of `nodes` that writes it by an operator (`Copier::writing_paths_by`): the next node is that form, over the same parts.
    fn write_paths_in_full(&mut self, nodes: std::ops::Range<usize>) {
        for k in nodes {
            if let Some(&Node::Path(None, a, a0, a1)) = self.nodes.get(k + 1)
                && type_and_ends(&self.nodes, NodeId(k as u32)) == Some([a, a0, a1])
            {
                self.nodes[k] = Node::Path(None, a, a0, a1);
            }
        }
    }

    /// This copy with the arguments written out that were shown as one mark (`Copier::folding_what_is_passed_on`).
    #[must_use]
    pub fn with_no_fold(mut self) -> Term {
        for k in 0..self.nodes.len() {
            if let Node::Sibling(written, whole) = self.nodes[k]
                && let Node::App(..) = self.node(written)
            {
                self.nodes[k] = Node::Sibling(whole, whole);
            }
        }
        self.plain = self.plain.map(|p| Box::new(p.with_no_fold()));
        self
    }

    /// Takes away every mark of [`Self::with_every_implicit_written`] that stands on a node after `after` (if there is one) and up to `last`.
    /// Returns whether there was one.
    fn write_in_full(&mut self, after: Option<NodeId>, last: NodeId) -> bool {
        let within = |id: NodeId| after.is_none_or(|after| after < id) && id <= last;
        let from = after.map_or(0, |after| after.0 as usize + 1);
        let mut any = false;
        self.write_paths_in_full(from..last.0 as usize + 1);
        for node in &mut self.nodes[from..=last.0 as usize] {
            if let Node::Implicit(_, _, told @ true) = node {
                (*told, any) = (false, true);
            }
        }
        let marks = self.quiet.len() + self.infix.len() + self.opened.len();
        let mut quiet = std::mem::take(&mut self.quiet);
        quiet.retain(|id| !within(*id) || self.is_read_in_one_spelling(*id));
        self.quiet = quiet;
        self.infix.retain(|(id, _)| !within(*id));
        self.opened.retain(|(id, _)| !within(*id));
        any || marks != self.quiet.len() + self.infix.len() + self.opened.len()
    }

    /// [`Self::with_every_implicit_written`], except that an application of an operator of which nothing is left out stays in
    /// operator form: `T (n + 0)`, not `T (◌+◌ n 0)`. For a term that is shown because it did not pass its check: what is left out
    /// of an ill-typed term may be the very thing that is wrong with it, and the operator form of such an application leaves
    /// nothing out.
    #[must_use]
    pub fn in_full_with_whole_operators_kept(&self) -> Term {
        let quiet = |id: NodeId| self.quiet.binary_search(&id).is_ok();
        let implicit = |id: NodeId| matches!(self.node(id), Node::Implicit(..));
        let whole = |(id, _): &(NodeId, Operator)| match self.node(*id) {
            Node::Con(_, args) => !quiet(*id) && !args.iter().any(|a| implicit(*a)),
            _ => {
                let mut head = *id;
                while let Node::App(f, u) = self.node(head) {
                    if quiet(head) || implicit(*u) {
                        return false;
                    }
                    head = *f;
                }
                !quiet(head) && self.opened_as(Syntax::Surface, head).is_none()
            }
        };
        let infix = self.infix.iter().copied().filter(whole).collect();
        let mut term = self.with_every_implicit_written();
        term.infix = infix;
        term.plain = (self.plain.as_ref()).map(|p| Box::new(p.in_full_with_whole_operators_kept()));
        term
    }

    /// The term with its implicit arguments, its level arguments and the types of its paths written. An operator that has such arguments is written prefix.
    #[must_use]
    pub(crate) fn with_implicits_shown(&self) -> Term {
        let implicit = |id: &NodeId| matches!(self.node(*id), Node::Implicit(..));
        let has_levels = |id: &NodeId| match self.node(*id) {
            Node::Def(_, ls) | Node::DataTy(_, ls) | Node::RecordTy(_, ls) | Node::Elim(_, ls) => {
                !ls.is_empty()
            }
            _ => false,
        };
        let has_none = |(id, _): &(NodeId, Operator)| {
            let mut head = *id;
            loop {
                head = match self.node(head) {
                    Node::Con(_, args) => return !args.iter().any(implicit),
                    Node::App(_, u) if implicit(u) => return false,
                    Node::App(f, _) | Node::Sibling(f, _) => *f,
                    _ => return !has_levels(&head),
                };
            }
        };
        let mut term = self.with_every_implicit_written();
        term.quiet = self.quiet.clone();
        term.quiet.retain(|id| !has_levels(id));
        term.infix = self.infix.iter().copied().filter(has_none).collect();
        term.opened = self.opened.clone();
        term
    }

    /// The term with each [`Node::Numeral`] written out as the constructors that it stands for, for a front
    /// end whose syntax has no numerals.
    ///
    /// # Panics
    /// If the nodes would then be 2³² or more.
    #[must_use]
    pub fn with_numerals_written_out(&self) -> Term {
        let mut nodes = self.nodes.clone();
        for at in 0..self.nodes.len() {
            let Node::Numeral(digits, items) = &self.nodes[at] else {
                continue;
            };
            let [zero, suc] = &**items;
            let value: u64 = digits.parse().expect("the copier's own digits");
            // (the outermost constructor takes the numeral's place, so that what refers to it still does)
            let mut inner = None;
            for k in 0..=value {
                let node = match inner {
                    None => Node::Con(zero.clone(), Box::new([])),
                    Some(id) => Node::Con(suc.clone(), Box::new([id])),
                };
                if k == value {
                    nodes[at] = node;
                } else {
                    inner = Some(NodeId(
                        u32::try_from(nodes.len()).expect("a term of fewer than 2^32 nodes"),
                    ));
                    nodes.push(node);
                }
            }
        }
        Term {
            nodes,
            root: self.root,
            cap: self.cap,
            home: self.home.clone(),
            // (the nodes that were there keep their places)
            quiet: self.quiet.clone(),
            own_names: self.own_names.clone(),
            elims: self.elims.clone(),
            infix: self.infix.clone(),
            opened: self.opened.clone(),
            lets: self.lets.clone(),
            implicit_binders: self.implicit_binders.clone(),
            behind_prim: self.behind_prim.clone(),
            wider_faces: self.wider_faces.clone(),
            marked_fields: self.marked_fields.clone(),
            untold_field: self.untold_field,
            in_faces: self.in_faces.clone(),
            values: self.values.clone(),
            of_the_context: self.of_the_context.clone(),
            lent: self.lent.clone(),
            plain: (self.plain.as_ref()).map(|p| Box::new(p.with_numerals_written_out())),
            plain_has_its_calls: self.plain_has_its_calls,
            supposes_a_line: self.supposes_a_line,
            calls_read: self.calls_read.clone(),
        }
    }
}

/// The arguments of `f {a} a0 a1`, if the node `id` is that.
pub(crate) fn type_and_ends(nodes: &[Node], id: NodeId) -> Option<[NodeId; 3]> {
    let applied = |id: NodeId| match nodes[id.0 as usize] {
        Node::App(f, u) => Some((f, u)),
        _ => None,
    };
    let (f, a1) = applied(id)?;
    let (f, a0) = applied(f)?;
    match nodes[applied(f)?.1.0 as usize] {
        Node::Implicit(_, a, _) => Some([a, a0, a1]),
        _ => None,
    }
}

/// The term as [`layout`] spells it, which is what a person wants to read. antt-elab also looks through
/// the `Debug` form of its errors for the metavariables that they show.
impl std::fmt::Debug for Term {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_tuple("Term")
            .field(&layout(self, None, None))
            .finish()
    }
}

/// A use of a name that cannot be renamed: an item's, a label's.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Ref {
    pub name: std::sync::Arc<str>,
    /// how many nearer names of the same spelling hide it (antt writes `c@k`); 0 for nearly all. For an item that can be written
    /// otherwise than whole in the module that the term was copied for ([`Term::home`]): 0 if one of those ways is free, else how many
    /// names hide the best of them. antt then writes the item's whole name, with no mark
    pub past: u32,
    /// the item is private to another module, or a `where` block binds it, so no text can name it where the term is shown
    /// ([`crate::copy::Copier::marking_what_cannot_be_written`]). antt writes its whole name in a mark, `‹private lib.M.f›` or
    /// `‹where-bound lib.M.f.@where.g›`. Of a variable: it is a binder `_` that was taken for unused and is not written, which should not happen. antt writes `_@0`,
    /// which no reader takes
    pub private: bool,
    /// a nearer name is spelled like the first segment of the item's whole name, its library's, and hides it: a variable, a label, a
    /// `where`-bound function, or something of the file's ([`crate::copy::Copier::knowing_what_hides_a_library`]). Where antt writes the
    /// whole name it then writes it behind [`ROOT_WORD`], `package.lib.M.f`, which nothing hides
    pub rooted: bool,
    /// how antt writes it
    pub written: Spelling,
    /// it is written by one bare word, and where the term is shown that word is a part of the name of an operator in scope: `x` under
    /// `◌x◌` ([`crate::copy::Copier::knowing_the_parts_of_operators`]). The surface language reads such a word as the part, and in parentheses
    /// as the name: antt writes `(x)`
    pub a_part: bool,
}

impl Spelling {
    pub fn is_out_of_reach(&self) -> bool {
        matches!(self, Spelling::OutOfReach(_))
    }

    /// The text, without any mark or [`ROOT_WORD`], for the item of the whole name `name`.
    pub fn text<'s>(&'s self, name: &'s str) -> std::borrow::Cow<'s, str> {
        use std::borrow::Cow::{Borrowed, Owned};
        match self {
            Spelling::ByName | Spelling::Whole | Spelling::OutOfReach(_) => Borrowed(name),
            Spelling::From(at) => Borrowed(&name[*at as usize..]),
            Spelling::As(text) | Spelling::Through(text) => Borrowed(text),
            Spelling::Used(path, _) => Borrowed(path.rsplit('.').next().unwrap_or(path)),
            Spelling::Behind(text, at) => Owned(format!("{text}.{}", &name[*at as usize..])),
        }
    }
}

impl Ref {
    /// The text by which antt writes it, without any mark or [`ROOT_WORD`].
    pub fn text(&self) -> std::borrow::Cow<'_, str> {
        self.written.text(&self.name)
    }

    /// What antt writes for it where no text can name it: a mark, by which the text says of itself that it cannot be read back.
    /// `None` for any other use. `names` writes a name as the text's reader wants it.
    pub fn mark(&self, names: Option<NameWriter>, mounts: &Mounts) -> Option<String> {
        let written = |name: &str| match (names, mounts.in_a_mark(name)) {
            (Some(write), name) => write(&name).into_owned(),
            (None, name) => name.into_owned(),
        };
        match &self.written {
            _ if self.private && crate::names::lifted_out(&self.name) => {
                Some(format!("‹where-bound {}›", written(&self.name)))
            }
            _ if self.private => Some(format!("‹private {}›", written(&self.name))),
            Spelling::OutOfReach(_) => Some(format!("‹out of reach {}›", written(&self.name))),
            _ => None,
        }
    }

    /// [`Ref::text`] of an operator that is written in operator form: that is by one name alone, its own or an `as` name, with nothing before it.
    fn operators_text(&self) -> &str {
        match self.text() {
            std::borrow::Cow::Borrowed(text) => text,
            std::borrow::Cow::Owned(_) => {
                unreachable!(
                    "internal error: the operator `{}` was noted as written in operator form, and its spelling stands behind a qualifier; this is a bug in antt, not in the file being checked: please report this",
                    self.name
                )
            }
        }
    }
}

/// The word that stands for the roots of the names, the libraries, in the surface language: `package.lib.M.x` reads `lib` among them alone,
/// whatever stands around it. It is a reserved word of that language (formerly the
/// word was `root`, whence the constant's name, which other crates use).
pub const ROOT_WORD: &str = "package";

/// A definition or a constructor that a term mentions.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Item {
    Known(Ref),
    /// a constructor that antt writes by its sort, `X.c`: another declaration in view has its name too, or it is the reader's own
    /// module's and a nearer name hides it
    BySort(Ref, std::sync::Arc<str>),
    /// the tables hold no such item: a placeholder, written as it stands
    Lost(Box<str>),
}

/// A universe level, as antt writes it, its parameters' names already written as the copier was told to
/// write them: the kernel gives a level's text and not its parts.
pub type Level = Box<str>;

/// A field of a [`Node::RecTy`]: its label, its type, and the name that binds it if the label does not, `x as x' : A` (only in the surface's part of a [`Node::Parted`]).
pub type FieldOfAType = (std::sync::Arc<str>, NodeId, Option<std::sync::Arc<str>>);

/// One form of core syntax. A binder holds the name chosen for it, which nothing in its scope hides.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Node {
    /// a bound variable: its de Bruijn index, and how it is named where it stands
    Var(u32, Ref),
    /// an index that no binder in view answers to
    Unbound(u32),
    /// A part of the term as its author wrote it (`Copier::showing_as_written`): the text. Both syntaxes write it as it is, in parentheses where it is
    /// nested and is more than one word.
    Written(std::sync::Arc<str>),
    Def(Item, Box<[Level]>),
    Let(std::sync::Arc<str>, NodeId, NodeId, NodeId),
    /// A record type in which a label cannot bind its field. For the surface's syntax: the type with such binders apart, `record {x as x' : ℕ; y : Vec ℕ x}`.
    /// For the core text's: the type as it is, `record {x : ℕ; y : Vec ℕ x@1}`. Or the type of a blank's `let` that the surface's syntax leaves to antt: `_`, and the type. Or what an `elim` matches on, with its type stated and without.
    Parted(NodeId, NodeId),
    /// the type, the term, and a name that no variable in view and no level parameter has, for the `let` that the surface syntax writes
    The(NodeId, NodeId, std::sync::Arc<str>),
    Type(Level),
    /// the binder is named exactly when the codomain mentions it
    Pi(Option<std::sync::Arc<str>>, NodeId, NodeId),
    /// A Π at an implicit position of a declared type's own telescope (`Copier::term_of_a_signature`). [`Syntax::Surface`] writes it `{x : A} → B` or `⦃x : A⦄ → B`, as the
    /// signature has it. It is always named: an argument is given to it by that name. The core text format writes it like a named Π.
    ImplicitPi(ImplicitName, NodeId, NodeId),
    Lam(std::sync::Arc<str>, NodeId),
    App(NodeId, NodeId),
    /// An argument, of an [`Node::App`] or a [`Node::Con`], that stands at an implicit position of its head's telescope
    /// (`Copier::knowing_implicits`): the position's name, the argument, and whether a printed argument determines it, so that
    /// [`Syntax::Surface`] leaves it out. The core text format writes it like any argument.
    Implicit(ImplicitName, NodeId, bool),
    /// a record type whose fields are `0`, `1` and so on; a component is named exactly when a later one
    /// mentions it
    Times(Box<[(Option<std::sync::Arc<str>>, NodeId)]>),
    RecTy(Box<[FieldOfAType]>),
    Rec(Box<[(std::sync::Arc<str>, NodeId)]>),
    Proj(NodeId, std::sync::Arc<str>),
    Meta(u32),
    DataTy(Ref, Box<[Level]>),
    RecordTy(Ref, Box<[Level]>),
    PathCon(Item, Box<[Level]>),
    Elim(Ref, Box<[Level]>),
    Con(Item, Box<[NodeId]>),
    /// An item of a `module _` block applied to the block's own level parameters and variables, shown at a place
    /// inside the block (`Copier::inside_blocks`). There the item's name alone means that. First the item as it is
    /// written there, which is what antt writes; then the whole application. Or an item with a mark for its arguments (`Copier::folding_what_is_passed_on`), and the whole
    Sibling(NodeId, NodeId),
    /// a native literal, in its extension's syntax
    Lit(Box<str>),
    /// A native literal that is too long to be written: the mark that stands for it ([`crate::print::literal`]). A text ends with it, and is cut there.
    TooLong(Box<str>),
    /// a closed term of a data type shaped like the natural numbers ([`crate::copy::unary_shape`]), as a
    /// numeral: the digits, then the type's zero and its successor
    Numeral(Box<str>, Box<[Item; 2]>),
    IType,
    I0,
    I1,
    CofType,
    CofTop,
    CofBot,
    /// The proposition symbol under which some definitions unfold: its kernel name, `lib.M.{g}`, which the core format writes; and those definitions,
    /// each as a use of it is written at the place, which the surface syntax writes: `Υ g`, `Υ {even, odd}`. None of them for a
    /// name that is not so made.
    CofSym(std::sync::Arc<str>, Box<[Ref]>),
    Prf,
    CofEq(NodeId, NodeId),
    CofAnd(NodeId, NodeId),
    CofOr(NodeId, NodeId),
    PrfType(NodeId),
    ILam(std::sync::Arc<str>, NodeId),
    CLam(std::sync::Arc<str>, NodeId),
    LamP(NodeId, NodeId),
    /// `Path A a₀ a₁`, or with a name `PathP (i. A) a₀ a₁`
    Path(Option<std::sync::Arc<str>>, NodeId, NodeId, NodeId),
    /// the binders, the type and the faces, which the binders scope over too
    Ext(Box<[std::sync::Arc<str>]>, NodeId, NodeId),
    /// one layer of an extension type that is not well formed
    ExtLayer(std::sync::Arc<str>, NodeId),
    ExtBody(NodeId, NodeId),
    ExtLam(std::sync::Arc<str>, NodeId),
    /// the head and the dimensions
    ExtApp(NodeId, Box<[NodeId]>),
    SubTy(NodeId, NodeId, NodeId),
    InS(NodeId),
    OutS(NodeId),
    Sys(Box<[(NodeId, NodeId)]>),
    /// `i. body`: the line of a coercion, the tube of a composition
    Bind(std::sync::Arc<str>, NodeId),
    Coe(NodeId, NodeId, NodeId, NodeId),
    FCoe(NodeId, NodeId, NodeId, NodeId),
    /// r, s, the line, the indices, the type of the term if [`Syntax::Surface`] writes it (the line at r, applied to the indices), the term
    TCoe(
        NodeId,
        NodeId,
        NodeId,
        Box<[NodeId]>,
        Option<NodeId>,
        NodeId,
    ),
    /// r, s and the type; the faces with their tubes; the cap
    HCom([NodeId; 3], Box<[(NodeId, NodeId)]>, NodeId),
    /// `V`, `vin` or `vproj`, and its arguments
    Univalence(&'static str, Box<[NodeId]>),
    /// r, s and the type; the faces, each with its tube and its side; the cap
    Box([NodeId; 3], Box<[(NodeId, NodeId, NodeId)]>, NodeId),
    /// r, s and the type; the faces with their tubes; the term
    Cap([NodeId; 3], Box<[(NodeId, NodeId)]>, NodeId),
    /// the copy stopped here: a display of the term is cut before it comes this far
    Cut,
    /// What stands here was not copied. It is an implicit argument that [`Syntax::Surface`] leaves out, or a part of one, for which a capped copy has no room left among
    /// such arguments (`Copier::with_output_cap`). So it stands in the argument of a [`Node::Implicit`]. That is left out, and the surface's text does
    /// not come here, unless the copy turned out to hold something that is always written. A text that does come here, as one that is written in full, is cut here, as at a
    /// [`Node::Cut`].
    Uncopied,
}

/// Binding strength of a printed form, for parentheses (weakest first).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Prec {
    /// λ, let, →
    Binder,
    /// an operator in operator form, `a + b`: in parentheses wherever anything else could bind it
    Op,
    /// `A × B`
    Times,
    /// the cofibration connectives, loosest first: ∨, then ∧, then an equation
    Or,
    And,
    Eqn,
    /// application, and what reads like one
    App,
    /// projection
    Proj,
    /// variables, plain references, bracketed forms
    Atom,
    /// no form binds so: where it is asked for, parentheses are written
    Bracketed,
}

/// At which precedence the head of an application, or of `@`, is written: as `print.rs`'s function
/// of this name, which says why.
fn head_prec(head: &Node) -> Prec {
    match head {
        Node::Type(_) | Node::Ext(..) | Node::Path(..) | Node::ExtLayer(..) => Prec::Atom,
        _ => Prec::App,
    }
}

/// What is still to be written.
enum Todo<'t> {
    Node(NodeId, Prec),
    /// `(i. body)`: the line of a coercion
    Line(NodeId),
    /// `i. body`: the tube of a composition
    Tube(NodeId),
    Text(&'t str),
    Number(u32),
    Name(&'t str),
    /// an implicit argument's name, in its braces
    Label(&'t str),
    /// a record's label
    FieldLabel(&'t str),
    /// a label behind the dot of a projection
    Projected(&'t str),
    Ref(&'t Ref),
    Item(&'t Item),
    Levels(&'t [Level]),
    /// what is written next is the name by which this node refers to something
    NameOf(NodeId),
    /// `}`, kept from a `-` or a `!` before it by a space
    CloseBrace,
    /// this node, whose text began at this byte, is written
    End(NodeId, usize),
    /// the leaf of this number is written ([`Leaves`])
    LeafEnd(usize),
    /// what is written next is noted as this, for the breaker of lines
    Note(Note),
}

/// What the writer notes of the byte at which something begins, for the breaker of lines ([`crate::lines`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Note {
    /// a line may be broken before it
    May(crate::lines::Joint),
    /// it is the bracket that opens a list whose items a separator sets apart
    Opens,
    /// it begins an item of such a list
    Item,
    /// it is the bracket that closes the list
    Closes,
}

/// The LEAVES of a term: what stands under its Πs, its tuple types and its record types, from the root down. `(x : A) → B x × C` has three: `A`, `B x`
/// and `C`. Everything that [`Syntax::Surface`] leaves out of a leaf rests on the application that it stands in, which lies inside the leaf; on a binder
/// that is printed earlier, with its type; or on a line of the goal's context. Nothing rests on a later leaf. So a leaf that a cut text shows whole is read
/// as it would be in the whole text.
struct Leaves {
    /// their roots, in the order in which they are printed. That is also the order of their numbers: a node is copied after its parts, and the
    /// parts in the order in which they are printed (`Copier`). So the nodes of leaf k are among those after root k - 1, up to root k; the others
    /// there are Πs, tuple types and record types, of which nothing is left out, and nodes that no text writes.
    roots: Vec<NodeId>,
    /// for each: whether its text was begun, and at which byte of the text it ended, if it did
    written: Vec<(bool, Option<usize>)>,
}

impl Leaves {
    fn none() -> Leaves {
        Leaves {
            roots: Vec::new(),
            written: Vec::new(),
        }
    }

    fn of(term: &Term) -> Leaves {
        let (mut roots, mut todo) = (Vec::new(), vec![term.root]);
        while let Some(id) = todo.pop() {
            match term.node(id) {
                Node::Pi(_, a, b) | Node::ImplicitPi(_, a, b) => todo.extend([*b, *a]),
                Node::Times(parts) => todo.extend(parts.iter().rev().map(|(_, t)| *t)),
                Node::RecTy(fields) => todo.extend(fields.iter().rev().map(|(_, t, _)| *t)),
                _ => roots.push(id),
            }
        }
        let written = vec![(false, None); roots.len()];
        Leaves { roots, written }
    }

    /// Whether the roots stand in the order of their numbers, as they should: if not, nothing is known of which nodes are a leaf's.
    fn in_order(&self) -> bool {
        self.roots.is_sorted()
    }

    /// The leaves that a text of `len` bytes begins and does not end.
    fn cut_short(&self, len: usize) -> Vec<usize> {
        let open = |(begun, end): &(bool, Option<usize>)| *begun && end.is_none_or(|end| end > len);
        (0..self.roots.len())
            .filter(|&k| open(&self.written[k]))
            .collect()
    }
}

/// Whether the argument `u` of the application `app` is not written in `syntax`.
fn left_out(term: &Term, app: NodeId, u: NodeId, syntax: Syntax) -> bool {
    is_told(term, u, syntax) || syntax == Syntax::Surface && term.is_quiet(syntax, app)
}

/// Whether `u` is an implicit argument or field that is not written in `syntax`, since the reader finds it.
fn is_told(term: &Term, u: NodeId, syntax: Syntax) -> bool {
    syntax == Syntax::Surface
        && matches!(term.node(u), Node::Implicit(x, _, told) if *told || x.has_no_name())
}

/// Puts on `s` the operator `name`, which the node `head` refers to, with `args` in its places: `a + b` for `◌+◌`. An argument that is
/// more than an application stands in parentheses, unless it is in operator form itself and `bare` says of it, at
/// its place, that it is read back as that operand without them.
fn in_operator_form<'t>(
    s: &mut Vec<Todo<'t>>,
    head: NodeId,
    name: &'t str,
    args: &[NodeId],
    bare: impl Fn(Place, NodeId) -> bool,
) {
    let (places, before) = (args.len(), s.len());
    let mut args = args.iter();
    let mut k = 0;
    let mut after_a_part = false;
    for piece in crate::atoms::pieces(name) {
        if s.len() > before {
            s.push(Todo::Text(" "));
        }
        if after_a_part {
            s.push(Todo::Note(Note::May(crate::lines::Joint::Part)));
        }
        match piece {
            crate::atoms::Piece::Hole => {
                k += 1;
                let arg = *args.next().expect("an argument for each place");
                let place = match k {
                    1 if name.starts_with(crate::atoms::HOLE) => Place::First,
                    _ if k == places && name.ends_with(crate::atoms::HOLE) => Place::Last,
                    _ => Place::Between,
                };
                let bare = bare(place, arg);
                s.push(Todo::Node(arg, if bare { Prec::Op } else { Prec::App }));
            }
            crate::atoms::Piece::Atom(part) => s.extend([Todo::NameOf(head), Todo::Name(part)]),
        }
        after_a_part = matches!(piece, crate::atoms::Piece::Atom(_));
    }
}

/// Where an operand stands in an operator's name: before its first part, after its last, or between two parts.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Place {
    First,
    Last,
    Between,
}

/// [`in_operator_form`]'s `bare`, for the application `id`.
fn bare_under(term: &Term, id: NodeId, syntax: Syntax) -> impl Fn(Place, NodeId) -> bool + '_ {
    let own = term.operator(syntax, id);
    move |place, operand| {
        (own.zip(operator_written(term, operand, syntax)))
            .is_some_and(|(own, its)| own.takes_bare(place, its))
    }
}

/// Whether an extension type whose boundary is `sys` is laid out as one writes it: in the surface syntax, if the boundary is a system
/// (and not, say, where the copy was cut).
fn as_written(term: &Term, sys: NodeId, syntax: Syntax) -> bool {
    syntax == Syntax::Surface && matches!(term.node(sys), Node::Sys(_))
}

/// How a function type's codomain `b` must bind. In the surface syntax `(i : 𝕀) → A [ φ ↦ u ]` is ONE form, the extension type. So
/// a subtype that is a codomain stands in parentheses: it is not to be read with the binder before it.
fn codomain(term: &Term, b: NodeId, syntax: Syntax) -> Prec {
    match term.node(b) {
        Node::SubTy(..) if term.is_quiet(syntax, b) => Prec::App,
        _ => Prec::Binder,
    }
}

/// Whether what is written for `id` is `e @ r̄`, which is the core format's form alone. Every atom after `@` is a dimension, so where more is
/// written after it on the same spine, it stands in parentheses: `(e @ r) x`. (The surface syntax writes `e r x`.)
fn is_a_written_at(term: &Term, mut id: NodeId, syntax: Syntax) -> bool {
    while let Some(written) = written_for(term, id, syntax) {
        id = written;
    }
    syntax == Syntax::Core && matches!(term.node(id), Node::ExtApp(..))
}

/// The node that is written where `id` stands, if that is another: a sibling is written as what stands for it; an application whose
/// argument is left out, as its function; a partial element, a λ at `{_ : A}` or a `let` that is written as its body, as the body; an `in_s`, an `out_s` or a projection that is not
/// written, as what stands under it; in the core format an implicit argument, as its term; and a record type that was copied for each syntax, as that syntax's copy.
fn written_for(term: &Term, id: NodeId, syntax: Syntax) -> Option<NodeId> {
    match term.node(id) {
        Node::Sibling(written, _) => Some(*written),
        Node::App(f, u) if left_out(term, id, *u, syntax) => Some(*f),
        Node::Implicit(_, u, _) if syntax == Syntax::Core => Some(*u),
        Node::Parted(_, as_it_is) if syntax == Syntax::Core => Some(*as_it_is),
        Node::Parted(parted, _) => Some(*parted),
        Node::LamP(_, body) | Node::Lam(_, body) if term.is_quiet(syntax, id) => Some(*body),
        Node::Let(_, _, value, body) if term.is_quiet(syntax, id) => {
            (!matches!(term.node(*value), Node::Var(..))).then_some(*body)
        }
        Node::InS(a) | Node::OutS(a) | Node::Proj(a, _) if term.is_quiet(syntax, id) => Some(*a),
        _ => None,
    }
}

/// The level of the built-in `×`, which the surface language reads as an operator, `infixr 2` (spec §2.3).
pub const TIMES_LEVEL: u32 = 2;

/// The number of the metavariable that stands for a part which a read-back left out (`antt_terms::quote::LEFT_OUT`).
const LEFT_OUT: u32 = antt_terms::quote::LEFT_OUT.0;

/// The operator in whose form the node `id` is written, if it is written in operator form. A product none of whose components is
/// named, `A × B`, is: `×` is read as an operator. (One with a named component, `(x : A) × B`, binds its name to the end of the
/// run of terms that it stands in, and keeps its parentheses wherever it is an operand or a domain.)
fn operator_written(term: &Term, mut id: NodeId, syntax: Syntax) -> Option<Operator> {
    loop {
        // (asked of each node that is come to: what is written for a node may be in operator form though the node is not)
        if let Some(operator) = term.operator(syntax, id) {
            return Some(operator);
        }
        if let Node::Times(parts) = term.node(id)
            && syntax == Syntax::Surface
            && parts.iter().all(|(name, _)| name.is_none())
        {
            let fixity = Fixity {
                assoc: Assoc::Right,
                level: TIMES_LEVEL,
            };
            return Some(Operator::named("◌×◌", Some(fixity)));
        }
        id = written_for(term, id, syntax)?;
    }
}

/// How many bytes the labels of a chain of projections take at most in one word, with their dots.
const LONGEST_CHAIN: usize = 64;

/// The labels that stand in one word at the end of a chain of projections: how many bytes they take.
#[derive(Clone, Copy, Default)]
pub struct Chain(usize);

impl Chain {
    /// The chain with `label` behind it, and whether what stands before the label is put in parentheses first. It is where the word would grow too long, so that a line can
    /// be broken before the closing one.
    pub fn then(self, label: &str) -> (Chain, bool) {
        let own = 1 + label.len();
        let anew = self.0 > 0 && self.0 + own > LONGEST_CHAIN;
        let before = if anew { 0 } else { self.0 };
        (Chain(before + own), anew)
    }
}

/// The chain of projections that the surface syntax writes for the projection `id`, the innermost first. With each: whether what stands before its dot is put in parentheses
/// ([`Chain::then`]).
fn chain_of(term: &Term, mut id: NodeId) -> Vec<(NodeId, bool)> {
    let mut chain = Vec::new();
    while let Node::Proj(u, f) = term.node(id)
        && term.opened_as(Syntax::Surface, id).is_none()
    {
        chain.push((id, f));
        id = before_the_dot(term, *u);
    }
    let mut word = Chain::default();
    let settled = chain.into_iter().rev().map(|(id, label)| {
        let anew;
        (word, anew) = word.then(label);
        (id, anew)
    });
    settled.collect()
}

/// The node that the surface syntax writes where `id` stands.
fn before_the_dot(term: &Term, mut id: NodeId) -> NodeId {
    let syntax = Syntax::Surface;
    let by_a_name =
        |id| matches!(term.node(id), Node::Proj(..)) && term.opened_as(syntax, id).is_some();
    while !(term.is_infix(syntax, id) || by_a_name(id))
        && let Some(written) = written_for(term, id, syntax)
    {
        id = written;
    }
    id
}

/// Whether one of the names `lent`, which a host has put behind others, is `head.label` or goes on from it: a reader takes that before a field.
pub fn is_lent_behind<'n>(
    mut lent: impl Iterator<Item = &'n str>,
    head: &str,
    label: &str,
) -> bool {
    lent.any(|name| {
        let behind = name.strip_prefix(head).and_then(|it| it.strip_prefix('.'));
        (behind.and_then(|it| it.strip_prefix(label)))
            .is_some_and(|rest| rest.is_empty() || rest.starts_with('.'))
    })
}

/// Whether the surface language reads `.label` right behind what is written for `id` as a projection from it. If not, `id` stands in parentheses.
fn takes_the_dot(term: &Term, id: NodeId, label: &str) -> bool {
    let (syntax, id) = (Syntax::Surface, before_the_dot(term, id));
    let free = |name: &str| !is_lent_behind(term.lent.iter().map(|it| &**it), name, label);
    let r = match term.node(id) {
        Node::Proj(..) => return term.opened_as(syntax, id).is_none_or(free),
        Node::Rec(_) => return term.is_a_tuple(id),
        Node::Var(_, r) => r,
        Node::Def(Item::Known(r), ls) if heard(syntax, term, id, ls).is_empty() => r,
        _ => return false,
    };
    // (a part of an operator's name has its parentheses)
    (r.a_part && r.mark(None, &term.home.mounts).is_none())
        || (term.values.binary_search(&id).is_ok() && free(&r.text()))
}

/// Whether the labels are `0`, `1`, …, two at least.
fn is_a_tuple(fields: &[(std::sync::Arc<str>, NodeId)]) -> bool {
    fields.len() >= 2 && (fields.iter().enumerate()).all(|(k, (f, _))| **f == *k.to_string())
}

/// Whether the value at `v` is the field `label` of a variable or of a path of fields from one: that path's node.
fn kept_from(nodes: &[Node], (label, v): &(std::sync::Arc<str>, NodeId)) -> Option<NodeId> {
    let Node::Proj(base, f) = &nodes[v.0 as usize] else {
        return None;
    };
    let mut root = *base;
    while let Node::Proj(of, _) = &nodes[root.0 as usize] {
        root = *of;
