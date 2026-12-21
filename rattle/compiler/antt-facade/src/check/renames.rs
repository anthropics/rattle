// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The order of a generated constructor's fields is checked by its name, so no file that a snippet can
//! reach may pass it on under another.

use std::collections::BTreeSet;
use std::ops::Range;

use antt_elab::layout::layout;
use antt_elab::parse::parse;
use antt_elab::token::lex;
use antt_terms::StackBudget;

use crate::library::Library;
use crate::module::Definition;
use crate::outline::unescaped;
use crate::project::JOINER;
use crate::report::Error;

/// An error for each `pub use` that renames an item with the name of such a constructor.
pub(crate) fn renamed_constructors(libraries: &[Library], stack: StackBudget) -> Vec<Error> {
    let modules = || libraries.iter().flat_map(|it| it.generated().into_values());
    let definitions = modules().flat_map(|it| &it.definitions);
    let ordered = definitions.flat_map(Definition::constructors_of_several_fields);
    let ordered = BTreeSet::from_iter(ordered);
    if ordered.is_empty() {
        return Vec::new();
    }

    let used = modules().flat_map(|it| &it.used);
    let used = BTreeSet::from_iter(used.map(|it| it.names().join(JOINER) + JOINER));
    let in_reach = libraries.iter().filter(|library| {
        // A module that was split off is a library below its root.
        let name = format!("{}{JOINER}", library.name);
        used.iter().any(|it| name.starts_with(it))
    });
