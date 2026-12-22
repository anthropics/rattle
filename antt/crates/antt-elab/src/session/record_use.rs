












                            "the type of `{}` (for a data type or a record: its declaration) changed, or it is gone",
                            "whether `{}` is a part of the name of an operator that a `use` line of the file brings or a declaration above declares, or the word of a syntax that a `use` line brings, has changed since this was recorded; this declaration's report may show a bound variable whose name antt picked, which is kept off such a part or word, so the report could now name it otherwise",
                            "whether a `use` line of the file brings `{0}`, as a name or as what the names behind a qualifier begin with, or a declaration above declares it, has changed since this was recorded; this declaration's report may show a bound variable that cannot be written where it is shown, which is kept off such a spelling, so the report could now name it otherwise",
                            "whether a named block around this declaration has the name `{}` has changed since this was recorded; its report may write an item by that name",
                            "whether a path can begin with `{0}` has changed since this was recorded (a `use` line or a `mod` line); this declaration's report shows a field of a variable of that name which no text can write, as `({0}).f` if a path can begin so and as `{0}.f` if not",
                            "whether the file has a module under the word `{0}`, by a `use` line or a `mod` line, has changed since this was recorded; this declaration's report writes a field of the definition `{0}` as `({0}).f` if a module has that name and as `{0}.f` if not, so it could now be written otherwise",
                            "whether the header gives the word `{0}` for one item has changed since this was recorded: a `use` line, a declaration or an `open` line of the file, or what an imported module holds under the word; this declaration's report writes a type of paths as `Prim.{0}` where it does not, so it could now be written otherwise",
                            "which module of the header passes `{}` on has changed since this was recorded: a `use` line of this file, or a `pub` line of an imported module; the `use` lines under this declaration's goals go by it",
                            shown(name)
                            shown(part)
                            shown(word)
                            shown(word)
                            shown(word)
                            shown(word)
                            shown(word.trim_end_matches('.'))
                            shown(words.split(' ').next().unwrap_or_default())
                        "a data type with a constructor also named `{}` has been added or removed since this was recorded, so this declaration's report would print that constructor differently (by its name alone, or as sort.name)",
                        "a definition named exactly `{}` has appeared or disappeared since this was recorded; this declaration picked the name of a bound variable or an auxiliary definition by checking that name was free, so it would now pick differently",
                        "a module named `{name}` (definitions named `{name}.…`) has appeared or disappeared since this was recorded; this declaration displays a bound variable named `{name}`, which is renamed (`{name}'`) while such a module exists, so its report would now read differently"
                        "how `{}` resolves here, its type, its declared shape (kind, implicit arguments, constructors, fields, fixity) or whether it was admitted changed, or it is gone",
                        "how the file lets `{}` be written (by the name that a `use` line brings it under, behind a module's name, or whole; for an operator, in operator form and with which fixity) has changed since this was recorded (a `use` line, an `open`, a declaration or a fixity line came, went or changed; or, for an item to whose module no path leads from this file, what another module passes on; or where its library is mounted), so the report would now write it otherwise",
                        "the `unfolding` line of {}, or of something that it unfolds, changed, or the definition is gone",
                        "the axioms that `{}` rests on have changed since this was recorded",
                        "the body of `{}`, which this declaration unfolds, changed, or it is gone",
                        "what another module's table says of `{}` has changed since this was recorded",
                        "whether a path can begin with `{0}` has changed since this was recorded (the project's dependencies or mounts); this declaration's report shows a field of a variable of that name which no text can write, as `({0}).f` if a path can begin so and as `{0}.f` if not",
                        "{} no longer stand in the order in which they stood when this was recorded, or one of them is gone: they changed places in their module, or an import added or removed beneath one of their modules (or a library's dependencies in the project file) changed which module stands higher in the import graph; of two definitions that it compares antt unfolds first the one whose module stands higher, and of two of one module the later, so this declaration could now be elaborated differently",
                        (antt_text::names::names_for_a_symbol(name).iter().map(|d| format!("`{}`", shown(d)))).collect::<Vec<_>>().join(" and ")
                        (name.split(' ').map(|d| format!("`{}`", shown(d)))).collect::<Vec<_>>().join(" and ")
                        (OfTheHeader::AChild, _) => "whether the module has a child named `Prim` has changed since this was recorded; this declaration's report writes an item of the prelude, which stands behind `package.` while that child exists".to_string(),
                        (OfTheHeader::AModule, word) => format!(
                        (OfTheHeader::APart, part) => format!(
                        (OfTheHeader::AsAName, _) => "whether a `use` line of the file brings an item under the word `Prim`, or a declaration above declares that name, has changed since this was recorded; this declaration's report may write a name of the prelude's whole, `Prim.…`, which stands behind `package.` where that word is hidden so, so the report could now write it otherwise".to_string(),
                        (OfTheHeader::AsOneItem, word) => format!(
                        (OfTheHeader::AWord | OfTheHeader::Declared | OfTheHeader::AFixity, _) => "something that decides the `use` lines under this declaration's goals has changed since this was recorded: a word of the file, or what an imported module says of a name".to_string(),
                        (OfTheHeader::BeginsAPath, word) => format!(
                        (OfTheHeader::Brings | OfTheHeader::InAPattern, word) => format!(
                        (OfTheHeader::InABlock, word) => format!(
                        (OfTheHeader::PassedOn, words) => format!(
                        )
                        ),
                        ),
                        ),
                        ),
                        ),
                        ),
                        ),
                        ..
                        format!(
                        shown(name)
                        shown(name)
                        shown(name)
                        shown(name)
                        shown(name)
                        shown(name.split_once(' ').map_or(&**name, |(_, c)| c))
                        shown(name.split_once(' ').map_or(&**name, |(_, spelling)| spelling))
                        shown(name.trim_end_matches('.'))
                        why: NotUsed::Declined(_),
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
                    // (no record holds one: only a module's cached file does)
                    // (nor one of these)
                    _ => Ok(()),
                    from: RecordFrom::CacheDirectory,
                    from: RecordFrom::ThisRun,
                    ReadKind::BeginsAPath => "stale-begins-a-path",
                    ReadKind::BeginsAPath => format!(
                    ReadKind::Body => "stale-body",
                    ReadKind::Body => format!(
                    ReadKind::Brought => "stale-brought",
                    ReadKind::Brought => format!(
                    ReadKind::ConShared => "stale-con-shared",
                    ReadKind::ConShared => format!(
                    ReadKind::Entails => "stale-entails",
                    ReadKind::Entails => format!(
                    ReadKind::HeaderBrings => "stale-header-brings",
                    ReadKind::HeaderBrings => match OfTheHeader::asked_by(name) {
                    ReadKind::Iface => "stale-interface",
                    ReadKind::Iface => {
                    ReadKind::Instances => "stale-instances",
                    ReadKind::Instances => "the instances in scope are not those that were in scope when this was recorded, and this declaration looks one up".to_string(),
                    ReadKind::ModuleNamed => "stale-module-named",
                    ReadKind::ModuleNamed => format!(
                    ReadKind::Named => "stale-named",
                    ReadKind::Named => format!(
                    ReadKind::NameTaken => "stale-name-taken",
                    ReadKind::NameTaken => format!(
                    ReadKind::RestsOn => "stale-rests-on",
                    ReadKind::RestsOn => format!(
                    ReadKind::Scope => "stale-scope",
                    ReadKind::Scope => format!(
                    ReadKind::Standing => "stale-standing",
                    ReadKind::Standing => format!(
                    RecordUse::NotInstalled {
                    }
                    } => f.write_str("; elaborating it"),
                    },
                "a data type with a constructor also named `M.x` has been added or removed since this was recorded, so this declaration's report would print that constructor differently (by its name alone, or as sort.name)",
                "a definition named exactly `M.x` has appeared or disappeared since this was recorded; this declaration picked the name of a bound variable or an auxiliary definition by checking that name was free, so it would now pick differently",
                "a module named `M.x` (definitions named `M.x.…`) has appeared or disappeared since this was recorded; this declaration displays a bound variable named `M.x`, which is renamed (`M.x'`) while such a module exists, so its report would now read differently",
                "declined",
                "dropped",
                "how `M.x` resolves here, its type, its declared shape (kind, implicit arguments, constructors, fields, fixity) or whether it was admitted changed, or it is gone",
                "installed",
                "no-match",
                "none of this module's 7 records matches it (a record matches only while the group's text, what its names resolve to, its enclosing `mod _` blocks, and this check's options are all as recorded)",
                "none of this module's {given} records matches it (a record matches only while the group's text, what its names resolve to, its enclosing `mod _` blocks, and this check's options are all as recorded)"
                "stale-body",
                "stale-con-shared",
                "stale-interface",
                "stale-module-named",
                "stale-name-taken",
                "stale-scope",
                "the body of `M.x`, which this declaration unfolds, changed, or it is gone",
                "the type of `M.x` (for a data type or a record: its declaration) changed, or it is gone",
                ..
                assert_eq!(word, format!("stale-{}", read.word()));
                f.write_str(&self.0.sentence().unwrap_or_default())?;
                match self.0 {
                name: "M.x".to_string(),
                not_installed(RecordFrom::ThisRun, NotUsed::Declined("why".to_string())),
                NotUsed::Declined(_) => "declined",
                NotUsed::Declined(why) => why.clone(),
                NotUsed::Stale { read, .. } => match read {
                NotUsed::Stale { read, name } => match read {
                read,
                RecordUse::Dropped {
                RecordUse::Installed {
                return None;
                why: NotUsed::Stale { read, .. },
                }
                },
                },
                },
                },
            "{given}"
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            ("no-records", "this module has no records yet"),
            ("why".to_string(), "why; elaborating it".to_string())
            (r.sentence().unwrap(), r.said().to_string())
            (RecordUse::NotAsked, "not-asked"),
            (RecordUse::NotFound { given: 0 }, "no-records"),
            (RecordUse::NotFound { given: 7 }, "no-match"),
            (RecordUse::NotInstalled { from, why }, word)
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
            assert_eq!(r.sentence().is_none(), silent, "{word}");
            assert_eq!(r.word(), word);
            assert_eq!(said(word), (want.to_string(), want.to_string()));
            fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            given.starts_with("none of this module's 7 records matches it ("),
            if let RecordUse::NotInstalled {
            let (r, _) = all().into_iter().find(|(_, w)| *w == word).unwrap();
            let from = RecordFrom::CacheDirectory;
            let silent = matches!(word, "not-asked" | "dropped" | "installed");
            let why = NotUsed::Stale {
            RecordUse::Dropped { .. } => "dropped",
            RecordUse::Installed { .. } => "installed",
            RecordUse::NotAsked => "not-asked",
            RecordUse::NotAsked | RecordUse::Dropped { .. } | RecordUse::Installed { .. } => {
            RecordUse::NotFound { .. } => "no-match",
            RecordUse::NotFound { given } => format!(
            RecordUse::NotFound { given: 0 } => "no-records",
            RecordUse::NotFound { given: 0 } => "this module has no records yet".to_string(),
            RecordUse::NotInstalled { why, .. } => match why {
            RecordUse::NotInstalled { why, .. } => match why {
            said("declined"),
            stale(ReadKind::BeginsAPath, "stale-begins-a-path"),
            stale(ReadKind::Body, "stale-body"),
            stale(ReadKind::Brought, "stale-brought"),
            stale(ReadKind::ConShared, "stale-con-shared"),
            stale(ReadKind::Entails, "stale-entails"),
            stale(ReadKind::HeaderBrings, "stale-header-brings"),
            stale(ReadKind::Iface, "stale-interface"),
            stale(ReadKind::Instances, "stale-instances"),
            stale(ReadKind::ModuleNamed, "stale-module-named"),
            stale(ReadKind::Named, "stale-named"),
            stale(ReadKind::NameTaken, "stale-name-taken"),
            stale(ReadKind::RestsOn, "stale-rests-on"),
            stale(ReadKind::Scope, "stale-scope"),
            stale(ReadKind::Standing, "stale-standing"),
            {
            }
            }
            }
            } = &r
            },
            },
            };
        );
        );
        ]
        ] {
        assert!(
        assert_eq!(
        for (r, word) in all() {
        for (r, word) in all() {
        for (word, want) in [
        impl std::fmt::Display for Said<'_> {
        let given = RecordUse::NotFound { given: 7 }.sentence().unwrap();
        let not_installed = |from, why| RecordUse::NotInstalled { from, why };
        let said = |word: &str| {
        let stale = |read, word| {
        match self {
        Said(self)
        Some(match self {
        struct Said<'r>(&'r RecordUse);
        use crate::names::shown;
        vec![
        }
        }
        }
        }
        }
        })
        };
        };
    #[test]
    #[test]
    #[test]
    /// ([`crate::incr::GroupRecord::felt_the_limit`]), or one that antt cannot record.)
    /// ([`crate::records::Read::name`])
    /// ([`RecordUse::NotInstalled`]). It is kept for the code that names it.
    /// `given`: how many records of earlier runs the session was given for the module; the same
    /// a group that never gets a record: most that are not admitted whole, one cut short close to a limit
    /// A record stands under the key and was not used; nothing of it is in the session; the group was
    /// A sentence for a reader: why no record was used. `None` for `NotAsked`, `Dropped` (the
    /// declined record "; elaborating it". Made only if it is printed, which such a line seldom is.
    /// elaborated.
    /// for every group of the module. A pack that could not be used gives none.
    /// Front ends print the sentences, and hold them in tests.
    /// No record stands under the group's key; the group was elaborated. (So too, run after run, for
    /// Not made: a record whose install fails is declined
    /// Nothing was looked up. What [`super::DeclReport::new`] writes.
    /// One fixed word.
    /// One of each shape, with its word.
    /// report's error says it) and `Installed`.
    /// the first recorded read that no longer reads the same, those that name nothing under the module's name first; `name` as recorded
    /// The group's record was installed. Implies [`super::DeclReport::reused`].
    /// the module's pack in antt's cache directory
    /// the record does not fit the group or this session; the text is antt's reason
    /// this run made it, for an earlier group of the module with the same key
    /// What follows "not reused — " on a cache-debug line: [`RecordUse::sentence`], and after a
    CacheDirectory,
    Declined(String),
    Dropped { from: RecordFrom },
    fn a_sentence_is_made_where_a_group_was_elaborated_for_want_of_a_record() {
    fn all() -> Vec<(RecordUse, &'static str)> {
    fn each_shape_has_its_word_and_a_stale_read_s_is_the_kind_s_own() {
    fn the_sentences_whole() {
    Installed { from: RecordFrom },
    NotAsked,
    NotFound { given: usize },
    NotInstalled { from: RecordFrom, why: NotUsed },
    pub fn sentence(&self) -> Option<String> {
    pub fn word(&self) -> &'static str {
    pub(super) fn said(&self) -> impl std::fmt::Display + '_ {
    Stale { read: ReadKind, name: String },
    ThisRun,
    use super::*;
    }
    }
    }
    }
    }
    }
    }
#[cfg(test)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! (session/recorded.rs), never read from a pack and never written into one.
//! pack the record came from, and which read made it stale. Written by `admit_recorded`
//! What a session did about a record for a declaration's group ([`super::DeclReport::record`]): which
/// What the session did about a record for a declaration's group.
/// Where a record came from.
/// Why a record that stands under a group's key was not used.
impl RecordUse {
mod tests {
pub enum NotUsed {
pub enum RecordFrom {
pub enum RecordUse {
use crate::elab::OfTheHeader;
use crate::records::ReadKind;
}
}
}
}
}
