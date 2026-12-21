// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The mark `pattern` on a definition (s4 §4.10).

use crate::decl::Stated;
use crate::{El, Res};
use antt_tree::finding::parts::NoPattern;
use antt_tree::finding::{Scope, Thing};
use antt_tree::syntax::DeclId;

impl El<'_, '_> {
    fn no_pattern(&self, d: DeclId, why: NoPattern) -> antt_tree::Finding {
        Scope::DefinitionIsNoPattern {
            definition: Thing::Decl(d),
            why,
        }
        .at(self.tree[d].name.at)
    }

    pub fn may_be_a_pattern(&self, d: DeclId, in_a_block: bool) -> Res {
