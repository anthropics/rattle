// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What an error says, as data: a list of typed parts, which whoever shows the
//! error spells in its own syntax. [`antt_syntax`] is antt's. A part is English words, a term, a term of which only the beginning is shown, a place
//! in the text, an import that is advised, the refusal of an import, a notion of antt's syntax that a sentence names, a clause about antt's own print of two terms, a string not yet split into parts, or such a string that gives a hint.
//! A part has no `Display`: a term stays a term until its message is spelled.

use crate::span::{Handle, LineMap, Span};

/// One part of what an error says.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Part {
    /// English and its punctuation, backticks included, with no syntax of any language in it
    Words(std::borrow::Cow<'static, str>),
    /// A term or a type, copied out of the arena with its names chosen
    Term(std::sync::Arc<antt_text::show::Term>),
    /// A term of which the sentence wants a reminder and not the whole: antt's own spelling shows at most so many bytes of its print, and then `…`.
    /// The part holds the whole term: a front end cuts its own print as it sees fit, and the report lists the term whole.
    Clipped(std::sync::Arc<antt_text::show::Term>, u32),
    /// A place in the same text as the error's own span: for an error in a module's report, the
    /// module's text
    Place(Place),
    /// A line that the message advises to add to the file, which brings in a module or some of its names ([`Import`]). antt spells it as a `use` line. A front end whose
    /// files import otherwise spells it its own way ([`antt_syntax::message_spelling`]), or says that the module cannot be imported there. (Boxed: see below.)
    Import(Box<Import>),
    /// The refusal of an import: the sentence that says why a module which a `use` line or a host's import line names cannot be had, or does not give what the line asks of it
    /// ([`ImportRefused`]). antt spells it in its own words, which speak of libraries, `mod` lines and plug-ins. A front end whose authors know none of those goes by the data, and says it
    /// in their terms ([`antt_syntax::message_spelling`]). (Boxed: see below.)
    ImportRefused(Box<ImportRefused>),
    /// A module that stands in the way of a path in a term, or on a line that names a thing by a path, with why the file cannot have it ([`NotHad`]). (Boxed: see below.)
    NotHad(Box<NotHad>),
    /// A thing of antt's own syntax that the sentence names in passing, as "a `use` line" ([`Notion`]). antt spells it in its own words. A front end whose files have another thing in
    /// its place spells that ([`antt_syntax::message_spelling`]), and need not look for antt's words in a sentence.
    Notion(Notion),
    /// A clause about antt's own print of two terms: where the two first differ as printed, or what
    /// they compute to. It quotes pieces of that print, so a front end that prints terms its own way
    /// leaves it out.
    AsPrinted(String),
    /// Words and antt's syntax in one string, from code not yet split into parts
    Unsorted(String),
    /// A hint that says what to write or do, kept among what was found and not set apart with [`Message::advise`], so that the one line
    /// stays as it was. One string of words and antt's syntax. It is printed where it stands on one line, and first in lines
    /// ([`crate::report::laid_out`]).
    ToDo(String),
    /// A hint that may not bear on this refusal: it names something that the text mentions, that the printed terms show, or that a type is stuck on. In lines it comes
    /// after what is known. (Boxed: see below.)
    MayDo(Box<MayDo>),
}

/// [`Part::Notion`]: what is named. The article or the word before it ("a", "no", "this") stands in the words around the part.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[non_exhaustive]
pub enum Notion {
    /// A line of a file that imports: antt's "`use` line", or with `plural` "`use` lines".
    ImportLine { plural: bool },
}

impl Notion {
    /// one line that imports
    pub const IMPORT_LINE: Notion = Notion::ImportLine { plural: false };
    /// lines that import
    pub const IMPORT_LINES: Notion = Notion::ImportLine { plural: true };

    /// antt's own words for it.
    pub fn words(self) -> &'static str {
        match self {
            Notion::ImportLine { plural: false } => "`use` line",
            Notion::ImportLine { plural: true } => "`use` lines",
        }
    }
}

impl From<Notion> for Part {
    fn from(notion: Notion) -> Part {
        Part::Notion(notion)
    }
}

impl From<Notion> for Parts {
    fn from(notion: Notion) -> Parts {
        Part::from(notion).into()
    }
}

/// [`Part::Import`]'s line.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Import {
    /// the module's whole path, as the session names the module. (Where a text that a front end hands over names a path that no line brings, antt does not know the module:
    /// it is then that path.)
    pub module: String,
    /// the path by which antt's line names the module, from a library's name on: the whole path, or that of a row which passes the module on
    pub path: String,
    /// antt's line writes `package.` before `path`: in the file that the line is advised for, something nearer than the libraries is spelled like the path's first name.
    /// Whoever makes an import leaves it false, but for a host's leaf behind `package.` and a line that a print supposes: it is settled in one place, when the file has been read (`Message::spell_the_imports`)
    pub behind_package: bool,
    /// `path` is text as an author wrote it, with whatever marks it has, and antt's line repeats it as it is. It may apply the module, `(a.b {ℓ} t)`, or be `(a.b …)`, where the author is to
    /// write the arguments: the line drops these parentheses. (For antt's own line; a front end goes by `module`.)
    pub path_is_text: bool,
    /// the names that the line brings in, `from M use a`, each as the module's table spells it ([`crate::names::Name::of_canonical`] reads it; a front end that pastes it into antt's
    /// text writes it by [`crate::names::written`], which escapes `in`). One may be a path of such names, `N.s`: the member `s` of the item `N`, which is brought in as `s`; it is cut at its
    /// dots. None: the line brings in the module itself, `use M`
    pub names: Vec<String>,
    /// `use M as X`: the name under which the line brings the module in. It is a stand-in, `X` or `…`: the sentence around it says that the author chooses a name that is free
    pub renamed: Option<String>,
    /// The name under which the line brings the module in, where antt states that: a name, as the leaf that was refused has it, and no stand-in. antt's line says `as N` unless that is the last name of
    /// `path` already: `use L.Mid.AA`, where `L.Mid` passes `L.A` on as `AA`, has `AA` here. `None`: the line brings names, or says no more than its path. (Never beside `renamed`.)
    pub module_as: Option<String>,
    /// `from M use a as b`: the new name of the one name that the line brings in, as a table spells it
    pub name_as: Option<String>,
    /// the line is marked `pub`
    pub public: bool,
    /// the line is marked `unfoldable`
    pub unfoldable: bool,
}

impl Import {
    /// `from module use name`
    pub fn of(module: &str, name: &str) -> Import {
        Import {
            names: vec![name.to_string()],
            ..Import::module(module)
        }
    }

    /// `use module`
    pub fn module(module: &str) -> Import {
        Import {
            module: module.to_string(),
            path: module.to_string(),
            behind_package: false,
            path_is_text: false,
            names: Vec::new(),
            renamed: None,
            module_as: None,
            name_as: None,
            public: false,
            unfoldable: false,
        }
    }

    /// `from path use names` or `from path {levels} use names`: a line that a print supposes.
    pub(crate) fn supposed(
        path: &str,
        levels: Option<&str>,
        behind_package: bool,
        names: Vec<String>,
    ) -> Import {
        let line = Import {
            names,
            behind_package,
            ..Import::module(path)
        };
        let written = match behind_package {
            true => crate::names::written_behind_package(path),
            false => crate::names::written(path).into_owned(),
        };
        match levels {
            Some(levels) => line
                .by_the_path_as_written(&format!("({written} {})", crate::names::braces(levels))),
            None => line,
        }
    }

    /// With the module named by `path` in antt's line ([`Self::path`]).
    #[must_use]
    pub fn by_the_path(mut self, path: &str) -> Import {
        self.path = path.to_string();
        self
    }

    /// [`Self::by_the_path`] for a path as an author wrote it ([`Self::path_is_text`]).
    #[must_use]
    pub fn by_the_path_as_written(mut self, text: &str) -> Import {
        self.path_is_text = true;
        self.by_the_path(text)
    }

    /// `use module as name`, for a stand-in ([`Self::renamed`])
    #[must_use]
    pub fn renamed(mut self, name: &str) -> Import {
        self.renamed = Some(name.to_string());
        self
    }

    /// The line brings the module in under `name`, a name ([`Self::module_as`])
    #[must_use]
    pub fn module_as(mut self, name: &str) -> Import {
        self.module_as = Some(name.to_string());
        self
    }

    /// `from module use name as new` ([`Self::name_as`])
    #[must_use]
    pub fn name_as(mut self, new: &str) -> Import {
        self.name_as = Some(new.to_string());
        self
    }

    /// `[unfoldable] [pub] use …`
    #[must_use]
    pub fn marked(mut self, public: bool, unfoldable: bool) -> Import {
        (self.public, self.unfoldable) = (public, unfoldable);
        self
    }
}

/// The names at the top of a module's own scope, as its text shows them: its children, the names that the leaves of its header bring, and what it declares. At the head of a `use` path
/// such a name means no library: the loader reads it in the module's scope (`session::tree::Tree::find_all`), and a declaration spelled like the first name of a line that means a
/// library is refused. It answers the one question that is asked of a `use` line which antt itself proposes for the text ([`OwnScope::spell`]).
/// (Public because [`crate::scope::Admit`] is handed one. Only antt makes and asks it.)
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct OwnScope(Vec<String>, antt_text::show::Mounts);

impl OwnScope {
    /// That has the names `names`, each plain, as a module's name is kept.
    pub(crate) fn of(names: impl IntoIterator<Item = String>) -> OwnScope {
        let mut names: Vec<String> = names.into_iter().collect();
        names.sort_unstable();
        names.dedup();
        OwnScope(names, Default::default())
    }

    /// For a text for which libraries stand at `mounts`.
    pub(crate) fn among(self, mounts: &antt_text::show::Mounts) -> OwnScope {
        OwnScope(self.0, mounts.clone())
    }

    fn placed(&self, path: &str) -> String {
        self.1.written(path).into_owned()
    }

    /// `path` as the text writes it, if it goes through a named block of the text, whose whole name is among the names: from the block's name on.
    fn begun_at_a_block(&self, path: &str) -> Option<String> {
        let ends = path.match_indices('.').map(|it| it.0).chain([path.len()]);
        let is_one =
            |end: &usize| (self.0.binary_search_by(|it| it.as_str().cmp(&path[..*end]))).is_ok();
        let name = path[..ends.skip(1).find(is_one)?].rfind('.')? + 1;
        Some(crate::names::written(&path[name..]).into_owned())
    }

    /// Whether `first`, as the first name of a `use` path of the text with no `package.` before it, would not be read among the libraries.
    /// (`first` may come with the marks of an escape, as a text writes it; the names are kept without them.)
    pub(crate) fn covers(&self, first: &str) -> bool {
        let first = antt_text::atoms::canonical(first);
        (self.0.binary_search_by(|name| name.as_str().cmp(&first))).is_ok()
    }

    /// The path `path`, from a library's name on, as a new `use` line of the text writes it: behind `package.` exactly where the text's own scope covers its first name.
    pub(crate) fn written(&self, path: &str) -> String {
        if let Some(short) = self.begun_at_a_block(path) {
            return short;
        }
        let path = &self.placed(path);
        match self.covers(path.split('.').next().unwrap_or(path)) {
            true => crate::names::written_behind_package(path),
            false => crate::names::written(path).into_owned(),
        }
    }

    /// Has the refusal `why` of a path of the text say how the module is written there, where it says that ([`WhyNot::AtTheTop`]).
    pub(crate) fn spell_refusal(&self, why: &mut WhyNot) {
        if let WhyNot::AtTheTop {
            library,
            came: PathCame::Plain,
            behind_package,
            ..
        } = why
        {
            *behind_package = self.covers(antt_text::show::first_name(&self.placed(library)));
        }
    }

    /// Has antt's line for `import` written so. (A path that is an author's own text is repeated as it is.)
    pub(crate) fn spell(&self, import: &mut Import) {
        if let Some(short) = (self.begun_at_a_block(&import.path)).filter(|_| !import.path_is_text)
        {
            (import.path, import.path_is_text) = (short, true);
        }
        if !import.path_is_text {
            import.path = self.placed(&import.path);
        }
        let first = import.path.split('.').next().unwrap_or(&import.path);
        import.behind_package = !import.path_is_text && self.covers(first);
    }
}

impl From<Import> for Part {
    fn from(import: Import) -> Part {
        Part::Import(Box::new(import))
    }
}

impl From<Import> for Parts {
    fn from(import: Import) -> Parts {
        Part::from(import).into()
    }
}

/// [`Part::NotHad`]: the loader looked for `module` because a text holds a path through it, and the file cannot have it. No `use` line is refused: the path is.
///
/// An error whose message holds one is marked by the reason, where that says nothing against any text (`From<ScopeError> for ElabError`): with the limit that stopped the module, or as a bug
/// of antt's. So a right text that names such a module is not judged.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct NotHad {
    /// the module's whole name
    pub module: String,
    pub why: WhyNot,
    pub said: SaidOfAModule,
    /// as [`ImportRefused::mounts`]
    pub mounts: antt_text::show::Mounts,
}

/// How antt's sentence tells of a [`NotHad`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SaidOfAModule {
    /// "the module `M` cannot be had: …"
    CannotBeHad,
    /// "module `M` is private to …", "module `M`: …" ([`WhyNot::said_of`])
    ByItsName,
}

impl NotHad {
    /// antt's words.
    pub fn words(&self) -> String {
        let (module, why) = (self.mounts.written(&self.module), self.why.by(&self.mounts));
        match self.said {
            SaidOfAModule::CannotBeHad => format!(
                "the module `{}` cannot be had: {}",
                crate::names::written(&module),
                why.words()
            ),
            SaidOfAModule::ByItsName => why.said_of(&module),
        }
    }
}

impl From<NotHad> for Part {
    fn from(not_had: NotHad) -> Part {
        Part::NotHad(Box::new(not_had))
    }
}

impl From<NotHad> for Parts {
    fn from(not_had: NotHad) -> Parts {
        Part::from(not_had).into()
    }
}

/// [`Part::ImportRefused`]'s refusal: of a `use` line, or of an import line that a host states as data.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct ImportRefused {
    /// the module as the line names it: the beginning of the `use` path at which the walk down the tree of modules ended, or the name that a host's line states. It may be short
    /// (`A.B` for `lib.A.B` in the library `lib`), and has no marks of an escape (`esc.of` for `esc.«of»`). With [`WhyNot::NoSuchName`] it goes on through the rows that denote modules, up to
    /// the module that has no such name. For the whole path, as far as antt knows it: [`WhyNot::module`]
    pub written: String,
    /// the module that the line stands in, by its whole name. `None`: a text that was given no name; and the lexer's and the formatter's refusal, which are not told it
    pub from: Option<String>,
    pub why: WhyNot,
    /// where libraries are mounted for that module: antt's words write each module as its text does
    pub mounts: antt_text::show::Mounts,
}

impl ImportRefused {
    /// A maker, for whoever builds one outside antt: see [`WhyNot::private`] and the makers beside it.
    pub fn new(written: &str, from: Option<&str>, why: WhyNot) -> ImportRefused {
        ImportRefused {
            written: written.to_string(),
            from: from.map(str::to_string),
            why,
            mounts: Default::default(),
        }
    }

    /// antt's sentence.
    pub fn words(&self) -> String {
        match &self.why {
            WhyNot::NoSuchBeginning { first, .. } if self.mounts.hide(first) => format!(
                "module `{}`: that library is mounted here, at `{}`, so its name cannot be written",
                crate::names::shown(first),
                crate::names::shown(&self.mounts.written(first))
            ),
            why => why.by(&self.mounts).with_the_remedy(self.finding()),
        }
    }

    /// antt's sentence without what it advises ([`WhyNot::remedy`]): for a front end that gives its own advice after it. (Not [`Message::finding`], which is all that a message found, this
    /// sentence's advice too.)
    pub fn finding(&self) -> String {
        let why = self.why.by(&self.mounts);
        let finding = why.finding();
        match &why {
            // (These two are said of the module that was had, and go on from its name. The first names it as the line does: its own path may be private.)
            // (the first is a part of a finding, which states each name with its escape)
            WhyNot::NoSuchName { .. } => {
                let written = self.mounts.written(&self.written);
                format!("module `{}` {finding}", crate::names::shown(&written))
            }
            WhyNot::NotPassedOn { module, .. } => {
                format!("module `{}` {finding}", crate::names::shown(module))
            }
            // (these two repeat a first name as it was written)
            WhyNot::NoSuchBeginning { .. } | WhyNot::AtTheTop { .. } => {
                format!("module `{}`: {finding}", crate::names::shown(&self.written))
            }
            _ => {
                let written = self.mounts.written(&self.written);
                format!("module `{}`: {finding}", crate::names::shown(&written))
            }
        }
    }
}

impl From<ImportRefused> for Part {
    fn from(refused: ImportRefused) -> Part {
        Part::ImportRefused(Box::new(refused))
    }
}

impl From<ImportRefused> for Parts {
    fn from(refused: ImportRefused) -> Parts {
        Part::from(refused).into()
    }
}

/// The message that is this refusal and no more. It comes with its matter, `matter::scope::Finding::ImportRefused`, whoever makes it.
impl From<ImportRefused> for Message {
    fn from(refused: ImportRefused) -> Message {
        Message::of(crate::matter::scope::Finding::ImportRefused {
            refused: Box::new(refused),
            by_a_glob: None,
        })
    }
}

/// Why a module cannot be had by whoever names it, or does not give what a line asks of it. The loader finds most of these out ([`crate::session::Modules::resolve`], the tree
/// of modules, the graph of imports) and hands them to the scope checker ([`crate::scope::Available`]); the scope checker finds the rest at the line. Each field that holds a path holds it whole, as the
/// session names the module. [`WhyNot::words`] has antt's words for each, and [`WhyNot::goes_on`] says how they join the module's name.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum WhyNot {
    /// The module `parent.child` is there, and is private to `parent` and the modules below it.
    Private {
        parent: String,
        child: String,
        /// the module from which the words say that it is to be named. `None`: they say "from elsewhere", as of an import that a host states
        named_from: Option<String>,
        /// the host gives the children of `parent` ([`crate::session::Modules::children_given`]), so there is no `mod` line to mark `pub`
        children_given: bool,
    },
    /// `parent` has no child `child`. Said of a module that is named whole, as a host names one.
    NoSuchChild {
        parent: String,
        child: String,
        /// as [`WhyNot::Private`]'s
        children_given: bool,
    },
    /// The path's first name is nothing in the importer's own scope (a child of it, a module that a `use` line of it brings), no module at the top of `library`, the importer's own
    /// library, which would be told otherwise, and no library that the importer may name: its own, or one that its library declares as a dependency.
    NoSuchBeginning {
        first: String,
        library: String,
        /// the host gives the children of the library's root
        children_given: bool,
        /// the text writes `package.` before the path, so that the importer's own scope was not asked
        behind_package: bool,
    },
    /// The path's first name is `first`, a module at the top of `library`, the importer's own library. It is in scope in the text of that library's root alone, whose child it is: a first
    /// name is read in the importer's own scope and then among the libraries. From the importer the module is `library.first`.
    AtTheTop {
        first: String,
        library: String,
        /// how the path came to antt, by which antt's words go
        came: PathCame,
        /// In the importer's text something nearer than the libraries is spelled like `library`, so that from there the module is written `package.library.first`. It is settled
        /// where an advised line's is ([`Import::behind_package`]): when the text has been read. Until then, and of a path that came as data, which meets no scope: false
        behind_package: bool,
    },
    /// The path names a module that no library can have, for the reason `why` ([`crate::project::Project::usable_module`]): so `c.c.M`, a module at the top of `c` that is spelled like
    /// `c` itself.
    NotUsable { why: String },
    /// `parent` is a module with children and no text, and the path goes on below it with `child`. That is no child of it that can be had, and no name of it either: a module with no
    /// text has none.
    NeitherChildNorName {
        parent: String,
        child: String,
        /// why `parent.child` cannot be read, in the resolver's or the plug-in's own words. `None`: `parent` has no such child
        of_the_child: Option<String>,
        /// why `parent` has no text, in the resolver's or the plug-in's own words
        of_the_parent: String,
    },
    /// The line brings syntax from `parent.child`, and `parent` has no such child.
    NoChildToGiveSyntax { parent: String, child: String },
    /// The line brings syntax, and no plug-in is registered for `root`, the first name of the path as it is written.
    NoPlugin { root: String },
    /// To import `module` here would close a cycle of imports. `on` has the modules on it, by their whole names, each before the one that it imports: the first is `module`, and the last is
    /// the importer, whose import of `module` would close the cycle. None stands twice. Where `module` reaches the importer by several ways, `on` is one of them. `words` name all of
    /// them, or the two ends alone.
    Cycle {
        module: String,
        words: String,
        on: Vec<String>,
        /// `module` alone is on the cycle, and its header declares its children: a path to a child that has no `mod` line ends in such a cycle
        may_lack_a_mod_line: bool,
    },
    /// `module` was found, and its check stopped before its end: at an error of its own, or at an import whose check had stopped. `bottom` says where it began. However long the chain of
    /// imports between the two, the reason holds the error once, and every importer on the chain shares it. So a refusal for this reason always passes on the error
    /// of another module than the one that it stands in: `bottom.module()`, whose own report has it.
    Stopped {
        module: String,
        by: StoppedBy,
        bottom: std::sync::Arc<Bottom>,
    },
    /// `module` was had, and has no `name` that the importer can name. It need not be the module that the line's path begins with: the path may go on through a row that denotes a
    /// module (`pub use lib.B as BB`). `name` is as antt keeps a name: [`crate::names::written`] writes it as a text does.
    NoSuchName { module: String, name: String },
    /// A `pub use` line names `module`, which is `parent.child` and private to `parent`.
    NotPassedOn {
        module: String,
        parent: String,
        child: String,
    },
    /// antt met a limit of the run on its way to `module`, and does not know whether it can be had. Nothing is found wrong with the line or with any text: a file that stops here was
    /// not judged, and neither was what imports it.
    AtALimit {
        module: String,
        limit: crate::elab::error::Limit,
        words: String,
    },
    /// Any other reason, in words alone: antt's own, or those of a resolver or a plug-in ([`WhyNot::in_the_words_of_a_resolver`]).
    InWords {
        /// the module's whole name, where the resolver gave the path one
        module: Option<String>,
        words: String,
        /// [`WhyNot::goes_on`]
        goes_on: bool,
    },
}

/// How a path came to antt ([`WhyNot::AtTheTop`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PathCame {
    /// in a text, with nothing before it: `use Top.{x}`
    Plain,
    /// in a text, behind `package.`: `use package.Top.{x}`
    BehindPackage,
    /// as data, from a host or a plug-in: a stated `use` line or import
    AsData,
}

/// Where a chain of stopped imports began ([`WhyNot::Stopped`]): the module, and the error that stopped it. That is an error of its own, or a cause of its own beside a stopped import
/// (`session::not_importable`).
///
/// An error holds a message, a message may hold the refusal of an import or a module that bars a path ([`NotHad`]), and the reason of either holds a `Bottom`. So that this goes two levels deep and no deeper, whoever builds the values
/// (with no `unsafe`), the fields are private and [`Bottom::new`] alone fills them (`tools/recursion-audit/allowed.txt` rests on that). To write one by hand does not compile:
/// ```compile_fail,E0451
/// # fn f(b: antt_elab::message::Bottom) {
/// let _ = antt_elab::message::Bottom { module: String::new(), ..b };
/// # }
/// ```
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Bottom {
    module: String,
    error: crate::elab::error::ElabError,
}

impl Bottom {
    /// The chain of stops began in `module`, with `stopped`. The held error is a fresh one, which keeps of `stopped` its kind, its place, the limit that raised it and its message (a host's handle with it), and
    /// nothing else in which a part can stand. In the message each refusal of an import that was itself stopped is put into antt's words, and so is each stopped module that bars a path. (Such a
    /// refusal stands there where the module has a cause of its own beside it.) The held message has no matter ([`Message::matter`]), since a matter can hold parts. By the three together the held error holds no `Bottom` in its turn. All else that `stopped` has, the module's own report has.
    pub fn new(module: &str, stopped: &crate::elab::error::ElabError) -> Bottom {
        let message = stopped.message.with_stopped_imports_in_words();
        let error = crate::elab::error::ElabError::new(stopped.kind.clone(), stopped.span, message);
        Bottom {
            module: module.to_string(),
            error: error.limited_by(stopped.limit),
        }
    }

    /// The module's whole name.
    pub fn module(&self) -> &str {
        &self.module
    }

    /// The error that stopped it ([`Bottom::new`] says what of it). Its span is a place in that module's text.
    pub fn error(&self) -> &crate::elab::error::ElabError {
        &self.error
    }

    /// [`ElabError::words`](crate::elab::error::ElabError::words) of the error. (A function of its own, and not written out in [`WhyNot::finding`]: it is the one step in the cycle of
    /// the functions that render words which `tools/recursion-audit/allowed.txt` can name by itself.)
    fn words(&self) -> String {
        self.error.words().into_owned()
    }
}

/// What stopped the check of a module ([`WhyNot::Stopped`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum StoppedBy {
    /// an error in its text, or in an import of it
    Errors,
    /// a limit of the run: nothing was found wrong
    ALimit,
    /// a bug of antt's
    ABug,
}

impl StoppedBy {
    /// What stopped a module whose check ended at the error `stopped`, by that error's marks: a limit, if it names one (`ElabError::limit`); else a bug of antt's, if its kind is one that
    /// only a bug produces ([`ElabError::blames_antt`](crate::elab::error::ElabError::blames_antt)); else errors.
    pub fn of(stopped: &crate::elab::error::ElabError) -> StoppedBy {
        match stopped.limit {
            Some(_) => StoppedBy::ALimit,
            None if stopped.blames_antt() => StoppedBy::ABug,
            None => StoppedBy::Errors,
        }
    }
}

/// Whether `words`, which a resolver or a plug-in hands over as a string, finish a sentence that a module's name begins: "is …", "has …" and "not found …" do. Of antt's own reasons
/// each variant knows ([`WhyNot::goes_on`]); only of words from outside is the first word asked, and only here.
fn begin_with_a_verb(words: &str) -> bool {
    ["is ", "has ", "not found"]
        .iter()
        .any(|verb| words.starts_with(verb))
}

/// What the child `child` of the module `parent` wants, to be one that everybody can name. `children_given`: as [`WhyNot::Private`]'s.
pub(crate) fn wants_pub(parent: &str, child: &str, children_given: bool) -> String {
    let parent = crate::names::written(parent);
    match children_given {
        // (there is no header to mend)
        true => format!(
            "it must be given as a `pub` child of `{parent}`, whose children are not declared by `mod` lines: the program that embeds antt gives them (`Plugin::children`)"
        ),
        false => format!(
            "it wants `pub mod {}` in `{parent}`",
            crate::names::written(child)
        ),
    }
}

/// Makers, for whoever builds a reason outside antt, as a front end's tests do. A maker keeps its signature when its variant gains a field, so a caller still compiles, where a literal
/// that names every field would not.
impl WhyNot {
    /// [`OwnScope::spell_refusal`], by the scope that `scope` gives, which is asked for only if the refusal says how the module is written.
    pub(crate) fn spell_for<'s>(&mut self, scope: &dyn Fn() -> &'s OwnScope) {
        if matches!(self, WhyNot::AtTheTop { .. }) {
            scope().spell_refusal(self);
        }
    }

    /// [`WhyNot::Private`]
    pub fn private(
        parent: &str,
        child: &str,
        named_from: Option<&str>,
        children_given: bool,
    ) -> WhyNot {
        WhyNot::Private {
            parent: parent.to_string(),
            child: child.to_string(),
            named_from: named_from.map(str::to_string),
            children_given,
        }
    }

    /// [`WhyNot::NoSuchBeginning`]
    pub fn no_such_beginning(first: &str, library: &str, children_given: bool) -> WhyNot {
        WhyNot::NoSuchBeginning {
            first: first.to_string(),
            library: library.to_string(),
            children_given,
            behind_package: false,
        }
    }

    /// [`WhyNot::AtTheTop`]
    pub fn at_the_top(first: &str, library: &str, came: PathCame) -> WhyNot {
        WhyNot::AtTheTop {
            first: first.to_string(),
            library: library.to_string(),
            came,
            behind_package: false,
        }
    }

    /// [`WhyNot::NotUsable`]
    pub fn not_usable(why: &str) -> WhyNot {
        WhyNot::NotUsable {
            why: why.to_string(),
        }
    }

    /// [`WhyNot::NoChildToGiveSyntax`]
    pub fn no_child_to_give_syntax(parent: &str, child: &str) -> WhyNot {
        WhyNot::NoChildToGiveSyntax {
            parent: parent.to_string(),
            child: child.to_string(),
        }
    }

    /// [`WhyNot::NoPlugin`]
    pub fn no_plugin(root: &str) -> WhyNot {
        WhyNot::NoPlugin {
            root: root.to_string(),
        }
    }

    /// [`WhyNot::NoSuchName`]
    pub fn no_such_name(module: &str, name: &str) -> WhyNot {
        WhyNot::NoSuchName {
            module: module.to_string(),
            name: name.to_string(),
        }
    }

    /// [`WhyNot::Stopped`], with `by` worked out from `bottom`'s error ([`StoppedBy::of`]). antt's own reasons always agree with that: a module hands its import's `bottom` up only where the
    /// same cause stopped both.
    pub fn stopped(module: &str, bottom: std::sync::Arc<Bottom>) -> WhyNot {
        WhyNot::Stopped {
            module: module.to_string(),
            by: StoppedBy::of(bottom.error()),
            bottom,
        }
    }

    /// Whether a checked file is held to this reason, by what it states of the paths that failed (`not-had`). A reason that is not listed here stops a text that goes on from it.
    /// `InWords` is listed though one such reason, that a module has not had its turn yet, is not so held; no path of a text is known to meet it.
    pub(crate) fn a_file_is_held_to_it(&self) -> bool {
        matches!(
            self,
            WhyNot::Private { .. }
                | WhyNot::NoSuchChild { .. }
                | WhyNot::NoSuchBeginning { .. }
                | WhyNot::AtTheTop { .. }
                | WhyNot::NotUsable { .. }
                | WhyNot::NeitherChildNorName { .. }
                | WhyNot::Cycle { .. }
                | WhyNot::InWords { .. }
        )
    }

    /// [`WhyNot::NotPassedOn`]
    pub fn not_passed_on(module: &str, parent: &str, child: &str) -> WhyNot {
        WhyNot::NotPassedOn {
            module: module.to_string(),
            parent: parent.to_string(),
            child: child.to_string(),
        }
    }
}

impl WhyNot {
    /// This reason, with each module as a text writes it for which libraries are mounted so. It is for words: [`WhyNot::words`] of it says what antt says.
    pub fn by(&self, mounts: &antt_text::show::Mounts) -> WhyNot {
        let mut why = self.clone();
        if mounts.is_empty() {
            return why;
        }
        let modules = match &mut why {
            WhyNot::Private {
                parent, named_from, ..
            } => [Some(parent), named_from.as_mut()],
            WhyNot::NoSuchChild { parent, .. }
            | WhyNot::NeitherChildNorName { parent, .. }
            | WhyNot::NoChildToGiveSyntax { parent, .. } => [Some(parent), None],
            WhyNot::AtTheTop { library, .. } => [Some(library), None],
            WhyNot::NoSuchName { module, .. } => [Some(module), None],
            WhyNot::NotPassedOn { module, parent, .. } => [Some(module), Some(parent)],
            WhyNot::Stopped { module, bottom, .. } => {
                let below = &mut std::sync::Arc::make_mut(bottom).module;
                [Some(module), Some(below)]
            }
            WhyNot::Cycle {
                module, words, on, ..
            } => {
                let written = |it: &String| crate::names::written(&mounts.written(it)).to_string();
                let all = Vec::from_iter(on.iter().chain([&*module]).map(written));
                *words = format!("{}{}", crate::session::A_CYCLE, all.join(" → "));
                [None, None]
            }
            // (these name no module, or name it in a resolver's words)
            WhyNot::NoSuchBeginning { .. }
            | WhyNot::NotUsable { .. }
            | WhyNot::NoPlugin { .. }
            | WhyNot::AtALimit { .. }
            | WhyNot::InWords { .. } => [None, None],
        };
        for module in modules.into_iter().flatten() {
            *module = mounts.written(module).into_owned();
        }
        why
    }

    /// A reason of antt's own that is a sentence by itself.
    pub(crate) fn whole(words: impl Into<String>) -> WhyNot {
        WhyNot::InWords {
            module: None,
            words: words.into(),
            goes_on: false,
        }
    }

    /// A reason in the words of a resolver or of a plug-in, of the module `module` if the path was given a name. They come as a string ([`crate::session::Modules::read`],
    /// [`crate::plugin::Plugin::module`]), so how they join the module's name is not known, and goes by their first word ([`begin_with_a_verb`]).
    pub fn in_the_words_of_a_resolver(module: Option<&str>, words: String) -> WhyNot {
        WhyNot::InWords {
            module: module.map(str::to_string),
            goes_on: begin_with_a_verb(&words),
            words,
        }
    }

    /// antt's words for the reason, as they stand after "module `M`: ": what is wrong ([`WhyNot::finding`]) and then what to do about it ([`WhyNot::remedy`]).
    pub fn words(&self) -> String {
        self.with_the_remedy(self.finding())
    }

    /// `finding`, which says what is wrong, and then [`WhyNot::remedy`], if there is one: after a colon, but in [`WhyNot::NoPlugin`]'s sentence after a semicolon, as it was always written.
    fn with_the_remedy(&self, finding: String) -> String {
        let joint = match self {
            WhyNot::NoPlugin { .. } => "; ",
            _ => ": ",
        };
        match self.remedy() {
            Some(remedy) => format!("{finding}{joint}{remedy}"),
            None => finding,
        }
    }

    /// What antt advises to do about it, where its words set that apart. It speaks of `mod` lines, or of the program that embeds antt: a front end whose authors know neither gives
    /// its own advice after [`WhyNot::finding`].
    pub fn remedy(&self) -> Option<String> {
        match self {
            WhyNot::Private {
                parent,
                child,
                named_from,
                children_given,
            } => {
                let from = match named_from {
                    Some(from) => format!("`{}`", crate::names::written(from)),
                    None => "elsewhere".to_string(),
                };
                let wants = wants_pub(parent, child, *children_given);
                Some(format!("to be named from {from} {wants}"))
            }
            WhyNot::NoSuchChild {
                parent,
                child,
                children_given,
            } => Some(wants_pub(parent, child, *children_given)),
            WhyNot::NotPassedOn { parent, child, .. } => Some(format!(
                "{}, or `use` here without `pub`",
                wants_pub(parent, child, false)
            )),
            WhyNot::Cycle {
                may_lack_a_mod_line: true,
                ..
            } => Some(
                "the path leads back to the module that writes it. If it names a child, add that child's `mod` line to that module's header; the module's own items need no `use` line".to_string(),
            ),
            WhyNot::NoPlugin { .. } => Some(
                "check or format this file with the program that embeds antt together with that plug-in (antt's docs/surface-syntax.md, on imported syntax)".to_string(),
            ),
            _ => None,
        }
    }

    /// What is wrong, in antt's words, without [`WhyNot::remedy`].
    pub fn finding(&self) -> String {
        // (A module's name is stated as a text must write it: one spelled like a keyword has its marks, `«package»`.)
        let written = |name: &str| crate::names::written(name).into_owned();
        match self {
            WhyNot::Private { parent, .. } => {
                format!(
                    "is private to `{}` and the modules below it",
                    written(parent)
                )
            }
            WhyNot::NoSuchChild {
                parent,
                child,
                children_given: true,
            } => format!(
                "module `{}` has no child `{}`, so it is no module",
                written(parent),
                written(child)
            ),
            WhyNot::NoSuchChild { .. } => "no `mod` line names it, so it is no module".to_string(),
            WhyNot::NoSuchBeginning {
                first,
                behind_package: true,
                ..
            } => format!(
                "not found: `package.` must be followed by a library's name, and `{}` is neither this library's name nor that of a library that it declares as a dependency. For a child of this module, or a module that a `use` line of it brings, leave `package.` out",
                written(first)
            ),
            WhyNot::NoSuchBeginning { first, .. } => format!(
                "not found: `{}` is no child of the module that writes it and no module that a `use` line of it brings, and it is neither this library's name nor that of a library that it declares as a dependency",
                written(first)
            ),
            WhyNot::AtTheTop {
                first,
                library: own,
                came,
                behind_package,
            } => {
                let whole = format!("{own}.{first}");
                let (first, own) = (written(first), written(own));
                match came {
                    PathCame::Plain => format!(
                        "`{first}` is a module at the top of the library `{own}`, and is not in scope here: a path's first name is read among this module's own `mod` children and what its `use` lines bring, and then among the libraries. From here it is `{}`",
                        match behind_package {
                            true => crate::names::written_behind_package(&whole),
                            false => written(&whole),
                        }
                    ),
                    PathCame::BehindPackage => format!(
                        "`package.` must be followed by a library's name, and `{first}` is neither `{own}` nor a library that `{own}` declares as a dependency. The module `{first}` of `{own}` is written `{}`",
                        crate::names::written_behind_package(&whole)
                    ),
                    PathCame::AsData => format!(
                        "a path that is handed over as data begins at the libraries, and `{first}` is none that `{own}` may name: its own name, or a library that it declares as a dependency. The module `{first}` of `{own}` itself is `{}`",
                        written(&whole)
                    ),
                }
            }
            WhyNot::NotUsable { why } => format!("is not a usable module — {why}"),
            WhyNot::NeitherChildNorName {
                parent,
                child,
                of_the_child,
                of_the_parent,
            } => {
                let (parent, child) = (written(parent), written(child));
                let no_child = match of_the_child {
                    Some(why) => why.clone(),
                    None => format!("`{parent}` has no such child"),
                };
                format!(
                    "{no_child}; nor is `{child}` a name of module `{parent}`, which has no text: {of_the_parent}"
                )
            }
            WhyNot::NoChildToGiveSyntax { parent, child } => format!(
                "module `{}` has no child `{}`, and only a module has syntax to give",
                written(parent),
                written(child)
            ),
            WhyNot::NoPlugin { root } => format!(
                "this import brings syntax, which only a plug-in's module exports, and no plug-in is registered for `{}` here",
                written(root)
            ),
            WhyNot::Stopped { module, by, bottom } => {
                let words = bottom.words();
                let stopped = match by {
                    StoppedBy::Errors => format!("has errors ({words})"),
                    StoppedBy::ALimit => {
                        format!("could not be checked, because a limit was met ({words})")
                    }
                    StoppedBy::ABug => {
                        format!("could not be checked, because of a bug in antt ({words})")
                    }
                };
                match *module == bottom.module {
                    true => stopped,
                    false => format!(
                        "rests on module `{}`, which {stopped}",
                        written(&bottom.module)
                    ),
                }
            }
            WhyNot::NoSuchName { name, .. } => format!(
                "has no `{}` that can be named from here",
                crate::names::shown(name)
            ),
            WhyNot::NotPassedOn { parent, .. } => format!(
                "is private to `{}` and the modules below it, so `pub use` cannot pass it on",
                written(parent)
            ),
            WhyNot::Cycle { words, .. }
            | WhyNot::AtALimit { words, .. }
            | WhyNot::InWords { words, .. } => words.clone(),
        }
    }

    /// Whether the words finish a sentence that the module's name begins, "module `M` is private to …", and so can follow the name with no colon. Else they are a sentence by
    /// themselves. (The sentence of a `use` line keeps its colon all the same: [`ImportRefused::finding`].)
    pub fn goes_on(&self) -> bool {
        match self {
            WhyNot::Private { .. }
            | WhyNot::NoSuchBeginning { .. }
            | WhyNot::NotUsable { .. }
            | WhyNot::NoSuchName { .. }
            | WhyNot::NotPassedOn { .. } => true,
            WhyNot::NoSuchChild { .. }
            | WhyNot::AtTheTop { .. }
            | WhyNot::NoChildToGiveSyntax { .. }
            | WhyNot::NoPlugin { .. }
            | WhyNot::Cycle { .. }
            | WhyNot::AtALimit { .. } => false,
            WhyNot::Stopped { module, by, bottom } => {
                *by == StoppedBy::Errors && *module == bottom.module
            }
            // (it begins with the resolver's words, where it has them)
            WhyNot::NeitherChildNorName { of_the_child, .. } => {
                of_the_child.as_deref().is_some_and(begin_with_a_verb)
            }
            WhyNot::InWords { goes_on, .. } => *goes_on,
        }
    }

    /// "module `M` is private to …", or "module `M`: import cycle: …" ([`WhyNot::goes_on`]).
    pub fn said_of(&self, module: &str) -> String {
        let join = if self.goes_on() { " " } else { ": " };
        format!(
            "module `{}`{join}{}",
            crate::names::written(module),
            self.words()
        )
    }

    /// The whole path of the module that is meant, as far as antt knows it. Where the module is not there, it is the path that it would have.
    pub fn module(&self) -> Option<String> {
        match self {
            WhyNot::AtTheTop { first, library, .. } => Some(format!("{library}.{first}")),
            WhyNot::Private { parent, child, .. }
            | WhyNot::NoSuchChild { parent, child, .. }
            | WhyNot::NeitherChildNorName { parent, child, .. }
            | WhyNot::NoChildToGiveSyntax { parent, child } => Some(format!("{parent}.{child}")),
            WhyNot::Cycle { module, .. }
            | WhyNot::AtALimit { module, .. }
            | WhyNot::Stopped { module, .. }
            | WhyNot::NoSuchName { module, .. }
            | WhyNot::NotPassedOn { module, .. } => Some(module.clone()),
            WhyNot::InWords { module, .. } => module.clone(),
            WhyNot::NoSuchBeginning { .. } | WhyNot::NotUsable { .. } | WhyNot::NoPlugin { .. } => {
                None
            }
        }
    }

    /// The limit of the run for want of which the module cannot be had, if that is the reason: antt met it on the way to the module, or it stopped the module or one that it rests on.
    /// Nothing is then found wrong with any text.
    pub fn limit(&self) -> Option<crate::elab::error::Limit> {
        match self {
            WhyNot::AtALimit { limit, .. } => Some(*limit),
            WhyNot::Stopped {
                by: StoppedBy::ALimit,
                bottom,
                ..
            } => bottom.error().limit,
            _ => None,
        }
    }

    /// Whether a bug of antt's stopped the module, or one that it rests on.
    pub fn is_a_bug_of_antts(&self) -> bool {
        matches!(
            self,
            WhyNot::Stopped {
                by: StoppedBy::ABug,
                ..
            }
        )
    }

    /// The report's name for the kind of reason (s7 §7.2).
    pub fn name(&self) -> &'static str {
        match self {
            WhyNot::Private { .. } => "private",
            WhyNot::NoSuchChild { .. } => "no-such-child",
            WhyNot::NoSuchBeginning { .. } => "no-such-beginning",
            WhyNot::AtTheTop { .. } => "at-the-top",
            WhyNot::NotUsable { .. } => "not-usable",
            WhyNot::NeitherChildNorName { .. } => "neither-child-nor-name",
            WhyNot::NoChildToGiveSyntax { .. } => "no-child-to-give-syntax",
            WhyNot::NoPlugin { .. } => "no-plugin",
            WhyNot::Cycle { .. } => "cycle",
            WhyNot::AtALimit { .. } => "limit",
            WhyNot::Stopped { .. } => "stopped",
            WhyNot::NoSuchName { .. } => "no-such-name",
            WhyNot::NotPassedOn { .. } => "not-passed-on",
            WhyNot::InWords { .. } => "in-words",
        }
    }
}

/// [`Part::MayDo`]'s hint.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct MayDo {
    /// one string of words and antt's syntax, as [`Part::ToDo`]'s
    pub hint: String,
    /// the definitions, by their whole names, that the hint advises to unfold, which a trial run can test
    /// ([`Message::a_trial_bore_the_hint_out`]); none, if it advises something else
    pub unfolds: Vec<String>,
    /// the hint says of definitions that they do not unfold where the refusal was made, or goes by that (the one on `omega`'s proofs). It is taken out again where that is found not to bear on
    /// the refusal, or where a note says the same ([`Message::drop_the_hints_on_unfolding`])
    pub on_unfolding: bool,
    /// this is `Clause::DoNotUnfold`'s hint on native operations, which can go alone ([`Message::drop_the_hint_on_native_operations`])
    pub on_natives: bool,
}

// Parts are built in stack frames before they go into a list. A variant that needs more than a string is boxed.
const _: () = assert!(size_of::<Part>() <= 4 * size_of::<usize>());
// (what a message holds beside what was found lies behind one pointer)
const _: () = assert!(size_of::<Message>() <= 4 * size_of::<usize>());

impl Part {
    /// [`antt_text::show::Term::shows_a_call_that_was_read`], of a term.
    pub fn shows_a_call_that_was_read(&self) -> bool {
        matches!(self, Part::Term(t) | Part::Clipped(t, _) if t.shows_a_call_that_was_read())
    }

    /// [`antt_text::show::Term::plain`], of a term: for whoever reads the print in the term's stead.
    #[must_use]
    pub fn plain(&self) -> Part {
        match self {
            Part::Term(t) if t.reads_otherwise_plainly() => Part::Term(t.plain().clone().into()),
            Part::Clipped(t, most) if t.reads_otherwise_plainly() => {
                Part::Clipped(t.plain().clone().into(), *most)
            }
            other => other.clone(),
        }
    }

    /// For a note, under which no `use` line stands: [`Self::plain`], if the term supposes one.
    #[must_use]
    pub fn with_whole_paths(&self) -> Part {
        match self {
            Part::Term(t) | Part::Clipped(t, _) if t.supposes_a_line() => self.plain(),
            other => other.clone(),
        }
    }

    /// The text of this part in a note: [`Self::with_whole_paths`], spelled.
    pub fn in_a_note(&self) -> String {
        antt_syntax::part(&self.with_whole_paths()).into_owned()
    }

    /// This part as a reminder of at most `most` bytes: a term as a [`Part::Clipped`]; words that stand for a term which is not shown, cut here and now.
    #[must_use]
    pub fn clipped(self, most: u32) -> Part {
        let cut = |text: &str| antt_syntax::clipped(text, most as usize);
        match self {
            Part::Term(term) => Part::Clipped(term, most),
            Part::Words(text) => Part::Words(cut(&text).into()),
            Part::Unsorted(text) => Part::Unsorted(cut(&text)),
            other => other,
        }
    }

    /// The term that this part quotes, unclipped. None of one that is clipped to less than a line: that only reminds of what was written, as in `cc`'s list of equations.
    pub(crate) fn quoted_whole(&self) -> Option<Part> {
        match self {
            Part::Term(_) => Some(self.clone()),
            Part::Clipped(term, most) if *most as usize > crate::report::BY_SHAPE.width => {
                Some(Part::Term(term.clone()))
            }
            _ => None,
        }
    }

    /// antt's own print of this part, for antt to look at ([`Print`]).
    pub fn print(&self) -> Print {
        Print(match self {
            Part::Term(t) | Part::Clipped(t, _) if t.reads_otherwise_plainly() => {
                antt_syntax::part(&self.plain()).into_owned()
            }
            _ => antt_syntax::part(self).into_owned(),
        })
    }
}

/// antt's own print of a part, for antt itself to look at: to measure it, to hold it against another print, to look into it.
///
/// It is no piece of a message. It has no `Display` and is no [`Parts`], and neither has a [`Part`] a `Display`: so a `format!` that is handed a term does not
/// compile, and what a message quotes stays a part until the message is spelled ([`m!`](crate::m) keeps it). A term that was made into a string on the way is one that no front end can
/// spell in its own syntax and no report can list. (This stops an accidental `format!`. A `String` is still a part, and
/// a whole [`Message`] still has a `Display`.)
///
/// It is the PLAIN print ([`Part::plain`]). antt holds prints against each other, measures them and looks into them to choose its words, and
/// what it chooses so must not hang on how a stuck eliminator is displayed. A part that stays a part until its message is spelled ([`antt_syntax::parts`]) shows the call.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Print(String);

impl std::ops::Deref for Print {
    type Target = str;
    fn deref(&self) -> &str {
        &self.0
    }
}

impl Print {
    /// The print as a string, for what holds strings and is no error's message: a note, a key of the report.
    pub fn into_text(self) -> String {
        self.0
    }
}

/// What a tactic that looked for a call in vain says where the goal, as printed, shows a call that the term does not hold.
pub const A_CALL_THAT_WAS_READ: &str = ". (A clause has fired here, so the recursive call that it left is really the function's eliminator. It is printed as the call, but this tactic does not see a call there. Give the lemma its arguments)";

/// [`A_CALL_THAT_WAS_READ`] where every lemma has its arguments already.
pub const A_CALL_THAT_WAS_READ_NO_ADVICE: &str = ". (A clause has fired here, so the recursive call that it left is really the function's eliminator. It is printed as the call, but this tactic does not see a call there)";

/// A place in a text. antt prints it as a line and a column. A front end that handed antt an excerpt
/// of a larger file can map the range ([`Place::at`]) back and print the place in that file.
///
/// Or the place of what a host built, which stands in no text: a ticket ([`crate::names::NameTable::place`]). antt invents no line and column
/// for it. The host knows it by its own handle ([`crate::session::ModuleReport::placed`] of [`Place::at`]), and prints it in its own way
/// ([`antt_syntax::message_placing`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Place {
    at: Span,
    /// the line of the range's start, counted from 1; 0 for a ticket
    line: u32,
    /// its column, counted from 1 in code points
    column: u32,
}

impl Place {
    /// The place `at`, a range of `src` on character boundaries, or a ticket; `lines` is `src`'s map.
    pub fn new(src: &str, lines: &LineMap, at: Span) -> Place {
        let (line, column) = match at.placed() {
            crate::span::Placed::Ticket(_) => (0, 0),
            _ => lines.line_col(src, at.start),
        };
        Place {
            at,
            line: line as u32,
            column: column as u32,
        }
    }

    /// Where `token` stands.
    pub(crate) fn of(token: &crate::token::Token) -> Place {
        Place {
            at: token.span,
            line: token.line + 1,
            column: token.col + 1,
        }
    }

    /// The range, in bytes of the text.
    pub fn at(&self) -> Span {
        self.at
    }

    /// The range `at` of `src`, which antt writes `3:1–3:20`: two places with a dash between. The first has the whole range; the second
    /// is empty and stands at the range's end, one past its last character.
    /// A ticket is one place.
    pub fn range(src: &str, lines: &LineMap, at: Span) -> Parts {
        if let crate::span::Placed::Ticket(_) = at.placed() {
            return crate::m![Place::new(src, lines, at)];
        }
        let end = Span {
            start: at.end,
            end: at.end,
        };
        crate::m![Place::new(src, lines, at), "–", Place::new(src, lines, end)]
    }
}

impl Part {
    /// This part, a term that is shown because it did not pass its check, with nothing left out that the surface language can write
    /// (`antt_text::show::Term::in_full_with_whole_operators_kept`).
    #[must_use]
    pub fn of_a_term_that_failed_its_check(self) -> Part {
        match self {
            Part::Term(term) => Part::Term(term.in_full_with_whole_operators_kept().into()),
            other => other,
        }
    }

    /// This part, if it is a term, with nothing left out that the surface language can write (`antt_text::show::Term::with_every_implicit_written`).
    #[must_use]
    pub fn with_every_implicit_written(self) -> Part {
        match self {
            Part::Term(term) => Part::Term(term.with_every_implicit_written().into()),
            other => other,
        }
    }

    /// [`Self::with_every_implicit_written`], and with no fold (`antt_text::show::Term::with_no_fold`).
    #[must_use]
    pub(crate) fn in_full(self) -> Part {
        match self {
            Part::Term(term) => {
                Part::Term(term.with_every_implicit_written().with_no_fold().into())
            }
            other => other,
        }
    }

    /// The net under the rules by which a print leaves something out. `one` and
    /// `other` are held against each other in one message, and `alike` says whether two prints fail to show the difference that the
    /// message is about. If the two are alike as they are, and are not alike in full, they are replaced by those fuller prints: so two
    /// constructors of one spelling come out behind their types. If a rule has a hole, the reader gets a longer message in place of two
    /// texts that read alike. The net does not reach what an exception leaves out: a full print leaves
    /// that out as well, since the surface language cannot write it.
    pub fn tell_apart(one: &mut Part, other: &mut Part, alike: impl Fn(&Part, &Part) -> bool) {
        if !alike(one, other) {
            return;
        }
        let full = [&*one, &*other].map(|part| part.clone().in_full());
        if !alike(&full[0], &full[1]) {
            [*one, *other] = full;
        }
    }
}

impl From<String> for Part {
    fn from(unsorted: String) -> Part {
        Part::Unsorted(unsorted)
    }
}
