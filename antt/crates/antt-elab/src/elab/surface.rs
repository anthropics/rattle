// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The context's record of the scoped tree's binders in scope: a persistent map from a binder's id to
//! what the context knows of it. Two pointers, the second `None`
//! unless the names are noted ([`Surface::noting_names`]).

use super::idmap::IdMap;
use crate::ast::BinderId;
use antt_terms::syntax::Name;
use std::rc::Rc;

pub(super) struct Surface<T> {
    /// each binder with a number that orders them: of two, the one bound later has the larger
    by_id: IdMap<(u32, BinderId, T)>,
    /// `None` unless this surface descends from [`Surface::noting_names`] with no id bound twice
    noted: Option<Rc<Noted>>,
}

/// What a slot says of the variable that it names, if it names one.
pub(super) trait Slot: Copy {
    fn level_and_name(self) -> Option<(u32, Name)>;
}

/// A slot that a text can name ([`BinderId::nameable`]), with its number among the binders.
#[derive(Clone, Copy)]
struct NotedSlot {
    nth: u32,
    level: u32,
    id: BinderId,
    name: Name,
}

/// For each name and for each level the innermost slot that a text can name, kept as the slots come into scope, so that a blank's names
/// can be told without going through every binder in scope.
#[derive(Default)]
struct Noted {
    /// by [`key`]
    by_name: IdMap<NotedSlot>,
    /// with each: whether an outer noted slot stands at the same level
    by_level: IdMap<(NotedSlot, bool)>,
}

/// One-to-one on `Name`s with today's hasher. [`Surface::named_at`] does not rely on that.
fn key(name: Name) -> u64 {
    use std::hash::BuildHasher;
    antt_terms::store::FixedState::default().hash_one(name)
}

impl Noted {
    fn with(&self, slot: NotedSlot) -> Noted {
        let level = u64::from(slot.level);
        let outer = self.by_level.get(level).is_some();
        Noted {
            by_name: self.by_name.insert(key(slot.name), slot),
            by_level: self.by_level.insert(level, (slot, outer)),
        }
    }
}

impl<T> Clone for Surface<T> {
    fn clone(&self) -> Self {
        Surface {
            by_id: self.by_id.clone(),
            noted: self.noted.clone(),
        }
    }
}

impl<T: Copy> Default for Surface<T> {
    fn default() -> Self {
        Surface {
            by_id: IdMap::default(),
            noted: None,
        }
    }
}

impl<T: Slot> Surface<T> {
    /// An empty surface that notes the names of the slots that come into scope, so that [`Surface::named_at`] can answer.
    pub(super) fn noting_names() -> Self {
        Surface {
            by_id: IdMap::default(),
            noted: Some(Rc::default()),
        }
    }

    /// What `Cx::writable_in` gives at `level` in a context of `n` levels, but that the caller looks whether the level is hidden.
    /// `Some(None)`: the level has no slot that a text can name, or it has one, which is a `_` (`blank`) or whose name an inner slot at a
    /// level below `n` has. `None`: what is noted cannot tell, and the caller goes through every binder. That is so if nothing is
    /// noted; if the level's innermost slot does not count and an outer one might; or if what has its name stands at no level below `n`.
    pub(super) fn named_at(
        &self,
        level: u32,
        n: u32,
        blank: Name,
    ) -> Option<Option<(Name, BinderId)>> {
        let noted = self.noted.as_ref()?;
        let Some((slot, outer)) = noted.by_level.get(u64::from(level)) else {
            return Some(None);
        };
        if slot.name == blank {
            return (!outer).then_some(None);
        }
        // (the filter is a guard: it lets nothing through that another name with the same key has overwritten)
        let innermost = (noted.by_name.get(key(slot.name))).filter(|s| s.name == slot.name)?;
        if innermost.nth == slot.nth {
            return Some(Some((slot.name, slot.id)));
        }
        (innermost.level < n && !outer).then_some(None)
    }

    /// The binder `id` comes into scope as `value`. A slot bound under [`BinderId::NONE`] is a slot no
    /// variable of the scoped tree can name: nothing is kept of it.
    /// `id` must not be in scope already: a binder left over from a scope that
    /// has ended would silently answer uses of `id`. A debug build panics; others replace the old one.
    pub(super) fn cons(&self, id: BinderId, value: T) -> Self {
        if id == BinderId::NONE {
            return self.clone();
        }
        debug_assert!(
            self.by_id.get(id.key()).is_none(),
            "a binder {id} comes into scope while an earlier binding of it is still in scope: a bug in antt, please report it with the text being checked"
        );
        let nth = self.by_id.inserts();
        let noted = match (&self.noted, value.level_and_name()) {
            // (an id bound again replaces its old slot in `by_id`, and what is noted of that slot would be stale: nothing is noted from
            // here on, and `Cx::writable_in` answers. A debug build has panicked above.)
            (Some(_), _) if self.by_id.get(id.key()).is_some() => None,
            (Some(noted), Some((level, name))) if id.nameable() => {
                let slot = NotedSlot {
                    nth,
                    level,
                    id,
                    name,
                };
                Some(Rc::new(noted.with(slot)))
            }
            (noted, _) => noted.clone(),
        };
        Surface {
            by_id: self.by_id.insert(id.key(), (nth, id, value)),
            noted,
