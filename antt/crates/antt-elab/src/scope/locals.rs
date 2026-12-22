











                                end: step as u32,
                                start: step as u32,
                            crate::token::TokIx(0),
                            end: step as u32,
                            false,
                            Span {
                            start: step as u32,
                            },
                        ),
                        kind: LocalKind::Term,
                        module_param: false,
                        name,
                        op_fixity: false,
                        self.innermost.insert(name, outer);
                        self.innermost.remove(&name);
                        site: Span {
                        var: crate::build::Var::of_tok(
                        },
                    "step {step}, name {n}"
                    &mut ops,
                    .enumerate()
                    .find(|(_, l)| l.name.as_deref() == Some(n));
                    .iter()
                    .rev()
                    _ => None,
                    ix.map(|(k, l)| (k, l.site)),
                    k if k < names.len() => Some(names[k].to_string()),
                    Local {
                    None => {
                    scan.map(|(k, l)| (k, l.site)),
                    Some(outer) => {
                    }
                    }
                    },
                "step {step}: the operator index tracks the locals"
                );
                );
                .wrapping_add(1442695040888963407);
                .wrapping_mul(6364136223846793005)
                assert_eq!(
                let ix = locals.lookup(n);
                let name = match rnd(8) {
                let scan = locals
                let to = rnd(locals.len() + 1);
                locals.lookup("◌+◌").is_some(),
                locals.push(
                locals.truncate(to, &mut ops);
                match shadowed {
                ops.is_part("+", u32::MAX),
                ops.unbind(&name, Layer::Local(self.slots.len() as u32));
                }
                };
            ((seed >> 33) as usize) % n
            );
            .and_then(|n| self.innermost.insert(n.clone(), slot));
            .as_ref()
            .name
            assert!(locals.lookup("_").is_none());
            assert_eq!(
            for n in names {
            if let Some(name) = l.name {
            if locals.is_empty() || rnd(5) != 0 {
            k = self.shadowed[k]?;
            let l = self.slots.pop().expect("nonempty");
            let shadowed = self.shadowed.pop().expect("one per slot");
            ops.bind(n, Layer::Local(slot as u32));
            seed = seed
            }
            }
            }
            } else {
        &self.slots
        for step in 0..5000 {
        if let Some(n) = &local.name {
        let &k = self.innermost.get(name)?;
        let mut k = *self.innermost.get(name)?;
        let mut locals = Locals::default();
        let mut ops = OpIndex::default();
        let mut rnd = move |n: usize| {
        let mut seed = 0x9e37_79b9_7f4a_7c15_u64;
        let names = ["x", "y", "f", "◌+◌", "xs", "n"];
        let shadowed = local
        let slot = self.slots.len();
        self.shadowed.push(shadowed);
        self.slots.last_mut().expect("a local was pushed").op_fixity = true;
        self.slots.push(local);
        Some((k, &self.slots[k]))
        Some((k, &self.slots[k]))
        while k >= n {
        while self.slots.len() > n {
        }
        }
        }
        }
        };
    #[test]
    /// [`Self::lookup`] among the first `n` locals: as it answered when they were all there were.
    /// `None` for binders with no usable name (`_`)
    /// a parameter of an enclosing `module _`
    /// a term, [`super::Scoper::guest_local`], may have a name that stands in no text)
    /// Bind `local` innermost; an operator-shaped name enters the operator index too.
    /// binders (λ, patterns, `let`) never do
    /// id. (For a binder of this text the id says `site`; a variable that a host binds around
    /// is keyed on, is all that changes after a push).
    /// Let the local just pushed carry its block's fixity (a flag, not the name the index
    /// may carry a fixity declared in its block (module parameters, record fields); other
    /// per slot: the slot of the nearer-out local its name shadowed when it was pushed, so
    /// Pop back to `n` locals.
    /// random pushes (named, anonymous, shadowing a few names many times over) and
    /// that popping it restores `innermost` without a search
    /// The index answers what scanning the locals from the innermost binder answers, under
    /// The innermost local named `name` and its slot.
    /// the variable it is to the surface builder: every use of it is made from this, or from its
    /// the wrong binder, which no type check catches when the types agree.
    /// truncations to random depths — a wrong restore on pop would resolve an occurrence to
    fn deref(&self) -> &[Local<'t>] {
    fn the_index_agrees_with_the_innermost_scan() {
    innermost: TextMap<String, usize>,
    pub(super) fn last_takes_fixity(&mut self) {
    pub(super) fn lookup(&self, name: &str) -> Option<(usize, &Local<'t>)> {
    pub(super) fn lookup_among(&self, name: &str, n: usize) -> Option<(usize, &Local<'t>)> {
    pub(super) fn push(&mut self, local: Local<'t>, ops: &mut OpIndex) {
    pub(super) fn truncate(&mut self, n: usize, ops: &mut OpIndex) {
    pub(super) kind: LocalKind,
    pub(super) module_param: bool,
    pub(super) name: Option<String>,
    pub(super) op_fixity: bool,
    pub(super) site: Span,
    pub(super) var: crate::build::Var<'t>,
    shadowed: Vec<Option<usize>>,
    slots: Vec<Local<'t>>,
    type Target = [Local<'t>];
    use super::{Local, LocalKind, Locals, OpIndex, Span};
    }
    }
    }
    }
    }
    }
    }
#[cfg(test)]
#[derive(Clone, Debug)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! from each bound name to its innermost slot: resolving a name — above all one that is NOT a
//! local, which would otherwise be compared with every enclosing binder before falling through
//! slice (through `Deref`) and pushes, truncates and looks up through the methods.
//! The locals in scope, innermost last (one vector), with an index
//! the vector and the index can only change together: the rest of the scope checker reads the
//! to the globals — costs a hash probe, not a walk over the binders. A module of its own so that
impl<'t> Locals<'t> {
impl<'t> std::ops::Deref for Locals<'t> {
mod tests {
pub(super) struct Local<'t> {
pub(super) struct Locals<'t> {
use super::optable::{Layer, OpIndex};
use super::{LocalKind, Span, TextMap};
}
}
}
}
}
