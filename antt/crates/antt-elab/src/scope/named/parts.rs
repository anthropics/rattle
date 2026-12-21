// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A named block that is opened again, `mod X {ℓ} {A} a where`.

use super::*;

/// What the first line of a block has bound, and the `unfolding` lines of its parts so far.
pub(super) struct Header<'t> {
    module: crate::build::Module<'t>,
    levels: Vec<TokIx>,
    locals: Vec<Local<'t>>,
    instances_above: Vec<InstanceTold>,
    unfolds: Vec<(Span, GlobalId)>,
}

impl<'a, 't> Scoper<'a, 't> {
    pub(in crate::scope) fn is_a_later_part(&self, name: TokIx) -> bool {
        self.named.parts.get(&name).is_some_and(|it| it.1 > 0)
    }

    /// Whether the names of the block that is named at `name`, which is given up, can be entered.
    pub(in crate::scope) fn has_a_place(&self, name: TokIx) -> bool {
        match self.named.parts.get(&name) {
            Some((k, 1..)) => self.named.all[*k].begun > 0,
            _ => self.check_the_name_of_a_block(name).is_ok(),
        }
    }

    /// The name at the last opening of a block between two of its parts that is `module`, or holds it.
    pub(super) fn is_opened_again_around(&self, module: &str) -> Option<TokIx> {
        let holds = |end: usize| {
            let it = &self.named.all[*self.named.by_module.get(&module[..end])?];
            let last = it.parts.last().map(|it| it.0);
            last.filter(|_| it.open.is_none() && it.begun < it.parts.len())
        };
        let ends = module.match_indices('.').map(|it| it.0);
        ends.chain([module.len()]).find_map(holds)
    }

    /// The declarations of all the parts of the block that is named at `name`.
    pub(in crate::scope) fn all_the_parts(&self, name: TokIx) -> Vec<DeclId> {
        let all = &self.named.all[self.named.parts[&name].0].parts;
        all.iter().flat_map(|it| it.2).copied().collect()
    }

    /// The block that is named at `name` is about to give up what it has bound since there were so many locals, levels and names to unfold.
    pub(in crate::scope) fn keep_the_header(
        &mut self,
        name: TokIx,
        module: crate::build::Module<'t>,
        [locals, levels, unfolds]: [usize; 3],
    ) {
        let place = self.modules.len() as u32;
        let above = self.instances_above.iter().filter(|it| it.0 == place);
        let header = Header {
            module,
            levels: self.levels[levels..].to_vec(),
            locals: self.locals[locals..].to_vec(),
            instances_above: above.cloned().collect(),
            unfolds: self.blocks_unfold.0[unfolds..].to_vec(),
        };
        self.named.all[self.named.parts[&name].0].header = Some(header);
    }

    /// The line that opens the block `it` again, and the names on it.
    fn line_of_names(&self, it: &cst::Decl, public: bool) -> (String, Vec<TokIx>) {
        let cst::Decl::Module {
            name: Some(name),
            levels,
            params,
            again,
            ..
        } = it
        else {
            unreachable!("a named block")
        };
        let levels = levels.iter().map(|it| (Some(it.open), it.names.clone()));
        let mut groups = Vec::from_iter(levels);
        for it in params {
            if let cst::Binder::Typed(it) | cst::Binder::Implicit(it) = it {
                let named = it.names.iter().filter(|it| self.is_name_tok(**it));
