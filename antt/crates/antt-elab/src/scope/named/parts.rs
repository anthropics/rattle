









                "no earlier `mod {} … where` is in this block, so this line cannot open one again. Give the parameters their types, `(x : A)`",
                "this line opens a block again, so it has the mark of the first and the names of its parameters: write `{line} where`"
                _ => format!(" {names}"),
                crate::names::shown(self.text(name))
                groups.extend(named.map(|name| (Some(it.open), vec![*name])));
                let named = it.names.iter().filter(|it| self.is_name_tok(**it));
                Some(BinderKind::Implicit) => format!(" {}", crate::names::braces(&names)),
                Some(BinderKind::Instance) => format!(" ⦃{names}⦄"),
            (self.level_places).insert(self.text(level), self.levels.len() as u32);
            )),
            )),
            *taken = lines.len();
            ..
            _ => None,
            _ => self.check_the_name_of_a_block(name).is_ok(),
            again,
            cst::LamBinder::Implicit { open, name, .. } => Some((Some(*open), vec![*name])),
            cst::LamBinder::Name(it) => Some((None, vec![*it])),
            if let cst::Binder::Typed(it) | cst::Binder::Implicit(it) = it {
            if params.is_empty() && levels.iter().all(|it| it.bounds.is_empty()));
            instances_above: above.cloned().collect(),
            last.filter(|_| it.open.is_none() && it.begun < it.parts.len())
            let _ = self.skip_module_body(admit, &mut Vec::new(), named, None, because)?;
            let because = "refused with a line of its block above";
            let it = &self.named.all[*self.named.by_module.get(&module[..end])?];
            let last = it.parts.last().map(|it| it.0);
            let named = (Some(name), body);
            let names = Vec::from_iter(names.iter().map(shown)).join(" ");
            levels,
            levels: self.levels[levels..].to_vec(),
            line += &match open.map(|it| self.kind_opened_by(it)) {
            locals: self.locals[locals..].to_vec(),
            module,
            name: Some(name),
            None => Some(format!(
            params,
            return Ok(Vec::new());
            self.levels.push(level);
            self.locals.push(local, &mut self.ops);
            self.record(self.span(at), self.site(site), kind);
            Some((k, 1..)) => self.named.all[*k].begun > 0,
            Some(line) => Some(format!(
            Some(line) if plain && line == written || first.is_some_and(|it| it.begun == 0) => None,
            unfolds: self.blocks_unfold.0[unfolds..].to_vec(),
            unreachable!("a named block")
            }
            };
        &mut self,
        &mut self,
        (it, body): (&'a cst::Decl, &'a [DeclId]),
        (line, groups.into_iter().flat_map(|it| it.1).collect())
        (name, public): (TokIx, bool),
        (self.errors).extend(refused.and_then(|it| self.err::<()>(self.span(name), it).err()));
        [locals, levels, unfolds]: [usize; 3],
        admit: &mut dyn Admit,
        all.iter().flat_map(|it| it.2).copied().collect()
        else {
        ends.chain([module.len()]).find_map(holds)
        for (at, (site, kind)) in names.into_iter().zip(Vec::from_iter(sites)) {
        for (open, names) in &groups {
        for it in params {
        for level in header.levels {
        for local in header.locals {
        groups.extend(again.iter().filter_map(|it| match it {
        if *taken == unfolds {
        let (lines, taken) = &mut self.blocks_unfold;
        let (unfolds, noted) = (self.blocks_unfold.0.len(), self.noted_by_a_telescope.len());
        let (written, names) = self.line_of_names(it, public);
        let above = self.instances_above.iter().filter(|it| it.0 == place);
        let all = &self.named.all[self.named.parts[&name].0].parts;
        let bases = [self.locals.len(), self.levels.len(), unfolds, noted];
        let bodies = (Some(name), body, body);
        let cst::Decl::Module {
        let ends = module.match_indices('.').map(|it| it.0);
        let first = k.map(|k| &self.named.all[k]);
        let frame = self.frame_of_a_named_block(name);
        let header = Header {
        let holds = |end: usize| {
        let k = (self.named.parts.get(&name)).map(|it| it.0);
        let levels = (header.levels.iter()).map(|it| (self.span(*it), ResKind::LevelParam));
        let levels = levels.iter().map(|it| (Some(it.open), it.names.clone()));
        let mut groups = Vec::from_iter(levels);
        let mut line = format!("{}mod {}", if public { "pub " } else { "" }, shown(name));
        let named = header.locals.iter().filter(|it| it.name.is_some());
        let names = names.into_iter().take_while(|_| refused.is_none());
        let names = Vec::from_iter(names);
        let place = self.modules.len() as u32;
        let place = self.modules.len() as u32;
        let plain = matches!(it, cst::Decl::Module { levels, params, .. }
        let refused = match first.map(|it| self.line_of_names(it.parts[0].1, it.public).0) {
        let shown = |it: &TokIx| crate::names::shown(self.text(*it));
        let sites = levels.chain(named.map(|it| (it.site, ResKind::Local(it.kind))));
        let Some(header) = k.and_then(|k| self.named.all[k].header.take()) else {
        lines.extend(header.unfolds);
        match self.named.parts.get(&name) {
        module: crate::build::Module<'t>,
        name: TokIx,
        self.body_of_a_block(header.module, (&[], None), bodies, bases, admit)
        self.frames.push(frame, &mut self.ops);
        self.instances_above.extend(header.instances_above);
        self.instances_above.retain(|it| it.0 < place);
        self.named.all[self.named.parts[&name].0].header = Some(header);
        self.named.parts.get(&name).is_some_and(|it| it.1 > 0)
        }
        }
        }
        }
        }
        }
        }
        } = it
        }));
        };
        };
        };
        };
        };
    ) -> SResult<Vec<Scoped>> {
    ) {
    /// The block `it`, which has `body`, is opened again. `public`: it is marked so.
    /// The block that is named at `name` is about to give up what it has bound since there were so many locals, levels and names to unfold.
    /// The declarations of all the parts of the block that is named at `name`.
    /// The line that opens the block `it` again, and the names on it.
    /// The name at the last opening of a block between two of its parts that is `module`, or holds it.
    /// Whether the names of the block that is named at `name`, which is given up, can be entered.
    fn line_of_names(&self, it: &cst::Decl, public: bool) -> (String, Vec<TokIx>) {
    instances_above: Vec<InstanceTold>,
    levels: Vec<TokIx>,
    locals: Vec<Local<'t>>,
    module: crate::build::Module<'t>,
    pub(in crate::scope) fn all_the_parts(&self, name: TokIx) -> Vec<DeclId> {
    pub(in crate::scope) fn block_goes_on(
    pub(in crate::scope) fn has_a_place(&self, name: TokIx) -> bool {
    pub(in crate::scope) fn is_a_later_part(&self, name: TokIx) -> bool {
    pub(in crate::scope) fn keep_the_header(
    pub(super) fn is_opened_again_around(&self, module: &str) -> Option<TokIx> {
    unfolds: Vec<(Span, GlobalId)>,
    }
    }
    }
    }
    }
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A named block that is opened again, `mod X {ℓ} {A} a where`.
/// What the first line of a block has bound, and the `unfolding` lines of its parts so far.
impl<'a, 't> Scoper<'a, 't> {
pub(super) struct Header<'t> {
use super::*;
}
}
