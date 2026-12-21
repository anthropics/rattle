




            (self.spelling(top, d, &written)).map_err(|why| self.no_pattern(it.d, why))?;
            .map(|(k, place)| place.is_none() && k >= shared);
            definition: Thing::Decl(d),
            false => Ok(()),
            true => Err(self.no_pattern(d, NoPattern::NoAbbrevByItself)),
            why,
        .at(self.tree[d].name.at)
        let (top, line) = (self.empty_cx(), self.decls.line.clone());
        let d = self.m.def_id(f);
        let it = (Thing::Decl(it.d), self.tree[it.d].name.at);
        let it = self.tree[d].sealing;
        let spelled =
        let top = self.unfolding(top, &line);
        let written = (it.places.implicit.iter().enumerate())
        let written = Vec::from_iter(written);
        match it.pattern && (it.opaque || in_a_block) {
        Scope::DefinitionIsNoPattern {
        self.repeats_are_forced(top, it, (d, spelled), (written, shared))
        }
        }
    /// The call of `f` comes to constructors and tuples over its arguments, and matching forces each argument that stands again.
    fn no_pattern(&self, d: DeclId, why: NoPattern) -> antt_tree::Finding {
    pub fn is_a_pattern(&mut self, it: &Stated, shared: usize, f: u32) -> Res {
    pub fn may_be_a_pattern(&self, d: DeclId, in_a_block: bool) -> Res {
    }
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The mark `pattern` on a definition (s4 §4.10).
impl El<'_, '_> {
use antt_tree::finding::parts::NoPattern;
use antt_tree::finding::{Scope, Thing};
use antt_tree::syntax::DeclId;
use crate::decl::Stated;
use crate::{El, Res};
}
