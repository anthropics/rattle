// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The locals in scope, innermost last (one vector), with an index
//! from each bound name to its innermost slot: resolving a name — above all one that is NOT a
//! local, which would otherwise be compared with every enclosing binder before falling through
//! to the globals — costs a hash probe, not a walk over the binders. A module of its own so that
//! the vector and the index can only change together: the rest of the scope checker reads the
//! slice (through `Deref`) and pushes, truncates and looks up through the methods.

use super::optable::{Layer, OpIndex};
use super::{LocalKind, Span, TextMap};

#[derive(Clone, Debug)]
pub(super) struct Local<'t> {
    /// `None` for binders with no usable name (`_`)
    pub(super) name: Option<String>,
    pub(super) site: Span,
    pub(super) kind: LocalKind,
    /// a parameter of an enclosing `module _`
    pub(super) module_param: bool,
    /// may carry a fixity declared in its block (module parameters, record fields); other
    /// binders (λ, patterns, `let`) never do
    pub(super) op_fixity: bool,
    /// the variable it is to the surface builder: every use of it is made from this, or from its
    /// id. (For a binder of this text the id says `site`; a variable that a host binds around
    /// a term, [`super::Scoper::guest_local`], may have a name that stands in no text)
    pub(super) var: crate::build::Var<'t>,
}

#[derive(Default)]
pub(super) struct Locals<'t> {
    slots: Vec<Local<'t>>,
    innermost: TextMap<String, usize>,
    /// per slot: the slot of the nearer-out local its name shadowed when it was pushed, so
    /// that popping it restores `innermost` without a search
    shadowed: Vec<Option<usize>>,
}

impl<'t> std::ops::Deref for Locals<'t> {
    type Target = [Local<'t>];
    fn deref(&self) -> &[Local<'t>] {
        &self.slots
    }
}

impl<'t> Locals<'t> {
    /// Bind `local` innermost; an operator-shaped name enters the operator index too.
    pub(super) fn push(&mut self, local: Local<'t>, ops: &mut OpIndex) {
        let slot = self.slots.len();
        if let Some(n) = &local.name {
            ops.bind(n, Layer::Local(slot as u32));
        }
        let shadowed = local
            .name
            .as_ref()
            .and_then(|n| self.innermost.insert(n.clone(), slot));
        self.shadowed.push(shadowed);
        self.slots.push(local);
    }

    /// Pop back to `n` locals.
    pub(super) fn truncate(&mut self, n: usize, ops: &mut OpIndex) {
        while self.slots.len() > n {
            let l = self.slots.pop().expect("nonempty");
            let shadowed = self.shadowed.pop().expect("one per slot");
            if let Some(name) = l.name {
                ops.unbind(&name, Layer::Local(self.slots.len() as u32));
                match shadowed {
                    Some(outer) => {
                        self.innermost.insert(name, outer);
                    }
                    None => {
                        self.innermost.remove(&name);
                    }
                }
            }
        }
    }

    /// The innermost local named `name` and its slot.
    pub(super) fn lookup(&self, name: &str) -> Option<(usize, &Local<'t>)> {
        let &k = self.innermost.get(name)?;
        Some((k, &self.slots[k]))
    }

    /// [`Self::lookup`] among the first `n` locals: as it answered when they were all there were.
    pub(super) fn lookup_among(&self, name: &str, n: usize) -> Option<(usize, &Local<'t>)> {
