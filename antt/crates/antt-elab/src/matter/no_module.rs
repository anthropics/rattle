// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `NoModule`: the file that a check names is no module of a library, so nothing of it is checked (docs/packaging.md §2.2). The seven reasons that `session::resolver_under` finds, and what a
//! host's own resolver says. The error's place is the top of the file, whatever its text holds.

use super::{FilePath, NamedItem, NamedModule, NotYet, Worded, Wording};

shaped! {
/// What is found.
pub enum Finding in NoModule {
    /// A project file governs the file, and the file lies under the `src` of none of its libraries.
    FileInNoLibraryOfItsProject = "file-in-no-library-of-its-project" {
        file: Box<FilePath>,
        /// where antt found it: always an absolute path
        project_file: Box<FilePath>,
        /// the libraries that it lists, in its order, under none of which the file lies; no word says them
        libraries: Vec<NamedItem>,
    },
    /// A host that says itself which module a text is (`ide::Surface::with_resolver`) says that this one is none.
    HostSaysThatTheFileIsNoModule = "host-says-that-the-file-is-no-module" {
        file: Box<FilePath>,
        /// why, in the host's words, which are the whole sentence
        why: Box<NotYet>,
    },
    /// The module that the file's place makes it has a file in both of its places.
    ModuleHasTwoFiles = "module-has-two-files" { file: Box<FilePath>, why: Box<NotYet> },
    /// The file's place makes it a module of a library, and no chain of `mod` lines leads to it from the library's root module.
    NoModLinesLeadToTheFile = "no-mod-lines-lead-to-the-file" {
        file: Box<FilePath>,
        /// the library under whose `src` it lies; no word says it by itself
        library: Box<NamedItem>,
        /// the module that its place makes it
        module: Box<NamedModule>,
        /// which line is wanting, and where
        why: Box<NotYet>,
    },
    /// No project file governs the file.
    NoProjectFile = "no-project-file" { file: Box<FilePath> },
    /// The file lies under a library's `src`, and its path there is no module's name.
    PathIsNoModuleName = "path-is-no-module-name" {
        file: Box<FilePath>,
        library: Box<NamedItem>,
    },
    /// What governs the file could not be found out: a project file cannot be read, or is ill made.
    ProjectFileCannotBeUsed = "project-file-cannot-be-used" {
        file: Box<FilePath>,
        why: Box<NotYet>,
    },
    /// The file's place gives it a name that no `use` line could write.
    UnusableModuleName = "unusable-module-name" {
        /// its path, which the sentence does not print: it says "this file"
        file: Box<FilePath>,
        library: Box<NamedItem>,
        /// the module that its place would make it, spelled by its name inside the library
        module: Box<NamedModule>,
        why: Box<NotYet>,
