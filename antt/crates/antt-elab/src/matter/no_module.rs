



                    .name(&module.0)
                    .name(library)
                    .name(library)
                    .not_yet(why)
                    .path(project_file)
                    .words(" but lies in none of its libraries' `src/` directories, so it is no module of theirs: move it under one of them, or name its folder under `src` in its library's project file (antt's docs/packaging.md §2.2)");
                    .words(" has no project file, and antt checks a file only as a module of a library. For a scratch file: call it `")
                    .words(" is governed by the project file ")
                    .words(" lies under library `")
                    .words(".antt`, which makes it the root module of a library, and put a project file beside it that holds {\"name\": \"scratch\", \"src\": \".\"} (antt's docs/packaging.md §2.2). For a file of a library whose `src` lies outside its project's folder: run antt from inside that folder. (No `")
                    .words("` stands in the file's folder or in any folder above it, and the nearest one in or above the working directory, if there is one, has no library whose `src` holds the file.)");
                    .words("`'s `src/` as module `")
                    .words("`'s `src/`, but its path there is no module name: each folder's name, and the file's before `.antt`, is one segment of the name, and a segment is not empty and holds no `.`; rename it");
                    .words("`, which is not a usable module name — ")
                    .words(crate::project::PROJECT_FILE)
                    .words(crate::project::RENAME_OR_MOVE);
                    .words(crate::project::ROOT_FILE)
                ..
                file, project_file, ..
                library,
                module,
                to.not_yet(why);
                to.path(file)
                to.path(file)
                to.path(file)
                to.path(file).words(" was not checked: ").not_yet(why);
                to.path(file).words(": ").not_yet(why);
                to.words("this file lies under library `")
                why,
            Finding::FileInNoLibraryOfItsProject {
            Finding::HostSaysThatTheFileIsNoModule { why, .. } => {
            Finding::ModuleHasTwoFiles { file, why }
            Finding::NoModLinesLeadToTheFile { file, why, .. } => {
            Finding::NoProjectFile { file } => {
            Finding::PathIsNoModuleName { file, library } => {
            Finding::UnusableModuleName {
            | Finding::ProjectFileCannotBeUsed { file, why } => {
            }
            }
            }
            }
            }
            }
            }
            } => {
            } => {
        /// its path, which the sentence does not print: it says "this file"
        /// the libraries that it lists, in its order, under none of which the file lies; no word says them
        /// the library under whose `src` it lies; no word says it by itself
        /// the module that its place makes it
        /// the module that its place would make it, spelled by its name inside the library
        /// where antt found it: always an absolute path
        /// which line is wanting, and where
        /// why, in the host's words, which are the whole sentence
        file: Box<FilePath>,
        file: Box<FilePath>,
        file: Box<FilePath>,
        file: Box<FilePath>,
        file: Box<FilePath>,
        file: Box<FilePath>,
        libraries: Vec<NamedItem>,
        library: Box<NamedItem>,
        library: Box<NamedItem>,
        library: Box<NamedItem>,
        match self {
        module: Box<NamedModule>,
        module: Box<NamedModule>,
        project_file: Box<FilePath>,
        why: Box<NotYet>,
        why: Box<NotYet>,
        why: Box<NotYet>,
        why: Box<NotYet>,
        }
    /// A host that says itself which module a text is (`ide::Surface::with_resolver`) says that this one is none.
    /// A project file governs the file, and the file lies under the `src` of none of its libraries.
    /// No project file governs the file.
    /// The file lies under a library's `src`, and its path there is no module's name.
    /// The file's place gives it a name that no `use` line could write.
    /// The file's place makes it a module of a library, and no chain of `mod` lines leads to it from the library's root module.
    /// The module that the file's place makes it has a file in both of its places.
    /// What governs the file could not be found out: a project file cannot be read, or is ill made.
    FileInNoLibraryOfItsProject = "file-in-no-library-of-its-project" {
    fn word(&self, to: &mut Wording) {
    HostSaysThatTheFileIsNoModule = "host-says-that-the-file-is-no-module" {
    ModuleHasTwoFiles = "module-has-two-files" { file: Box<FilePath>, why: Box<NotYet> },
    NoModLinesLeadToTheFile = "no-mod-lines-lead-to-the-file" {
    NoProjectFile = "no-project-file" { file: Box<FilePath> },
    PathIsNoModuleName = "path-is-no-module-name" {
    ProjectFileCannotBeUsed = "project-file-cannot-be-used" {
    UnusableModuleName = "unusable-module-name" {
    }
    },
    },
    },
    },
    },
    },
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `NoModule`: the file that a check names is no module of a library, so nothing of it is checked (docs/packaging.md §2.2). The seven reasons that `session::resolver_under` finds, and what a
//! host's own resolver says. The error's place is the top of the file, whatever its text holds.
/// What is found.
impl Worded for Finding {
pub enum Finding in NoModule {
shaped! {
use super::{FilePath, NamedItem, NamedModule, NotYet, Worded, Wording};
}
}
}
