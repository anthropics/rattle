























                    id,
                    level,
                    name,
                    nth,
                let slot = NotedSlot {
                s4.by_id(a),
                s4.by_id(b),
                s4.by_id(BinderId::at_byte(11))
                s4.by_id(c),
                Some(Rc::new(noted.with(slot)))
                };
            "a binder {id} comes into scope while an earlier binding of it is still in scope: a bug in antt, please report it with the text being checked"
            "no id finds the slot bound under none"
            "older versions stand"
            (
            (None, None),
            (noted, _) => noted.clone(),
            (s3.by_id(c), s1.by_id(b)),
            (Some(1), Some(3), Some(4), None)
            (Some(_), _) if self.by_id.get(id.key()).is_some() => None,
            (Some(noted), Some((level, name))) if id.nameable() => {
            ),
            .collect()
            .map(|(_, v)| v)
            // (an id bound again replaces its old slot in `by_id`, and what is noted of that slot would be stale: nothing is noted from
            // here on, and `Cx::writable_in` answers. A debug build has panicked above.)
            at(&noting().cons(id(1), (0, x)).cons(id(2), (5, x)), 0),
            at(&noting().cons(id(1), (0, y)).cons(id(2), (0, blank)), 0),
            BinderId::at_byte(10),
            BinderId::at_byte(30),
            BinderId::at_byte(400),
            by_id: IdMap::default(),
            by_id: IdMap::default(),
            by_id: self.by_id.clone(),
            by_id: self.by_id.insert(id.key(), (nth, id, value)),
            by_level: self.by_level.insert(level, (slot, outer)),
            by_name: self.by_name.insert(key(slot.name), slot),
            None
            None
            None
            None,
            noted,
            noted: None,
            noted: self.noted.clone(),
            noted: Some(Rc::default()),
            return (!outer).then_some(None);
            return self.clone();
            return Some(None);
            return Some(Some((slot.name, slot.id)));
            s4.by_id(BinderId::NONE),
            self.by_id.get(id.key()).is_none(),
            Some(self)
            }
        &self,
        (innermost.level < n && !outer).then_some(None)
        (self.innermost_first_by_id().into_iter())
        );
        );
        );
        );
        );
        );
        );
        // (in a context of two levels)
        // (the filter is a guard: it lets nothing through that another name with the same key has overwritten)
        // an inner binder of the same name hides it; of two slots of a level the inner one counts
        // not told: nothing is noted; the level's inner slot is hidden, or is a `_`, and it has another; what hides it is out of the context
        all.into_iter().map(|(_, id, v)| (id, v)).collect()
        all.sort_by_key(|(nth, ..)| std::cmp::Reverse(*nth));
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!((at(&hidden, 0), at(&hidden, 1)), (Some(None), told(x, 2)));
        assert_eq!((at(&two, 0), at(&two, 1)), (told(x, 1), told(y, 2)));
        assert_eq!((s.by_id(written), s.by_id(generated)), (Some(1), Some(2)));
        assert_eq!(at(&alias, 0), told(y, 3));
        assert_eq!(at(&noting().cons(id(1), (0, blank)), 0), Some(None), "`_`");
        assert_eq!(at(&noting().cons(id(1), (0, x)), 1), Some(None), "no slot");
        assert_eq!(at(&outer_may_do.cons(id(3), (1, x)), 0), None);
        assert_eq!(at(&Surface::default().cons(id(1), (0, x)), 0), None);
        assert_eq!(at(&unnameable, 0), Some(None), "no text names it");
        assert_eq!(later.innermost_first(), [6, 4, 3, 1]);
        assert_eq!(s.by_id(BinderId::at_byte(5)), None);
        assert_eq!(s.by_id(BinderId::generated(5)), None);
        assert_eq!(s4.innermost_first(), [4, 3, 1], "written at 30, 400 and 10");
        blank: Name,
        debug_assert!(
        fn level_and_name(self) -> Option<(u32, super::Name)> {
        fn level_and_name(self) -> Option<(u32, super::Name)> {
        if id == BinderId::NONE {
        if innermost.nth == slot.nth {
        if slot.name == blank {
        let (a, b, c) = (
        let (written, generated) = (BinderId::at_byte(10), BinderId::generated(10));
        let [x, y, blank] = ["x", "y", "_"].map(|s| g.terms().name(s));
        let _ = Surface::default().cons(a, 1).cons(a, 2);
        let a = BinderId::at_byte(10);
        let alias = hidden.cons(id(3), (0, y));
        let at = |s: &Surface<_>, level| s.named_at(level, 2, blank);
        let g = antt_terms::Globals::on(antt_terms::StackBudget::UNLIMITED);
        let hidden = noting().cons(id(1), (0, x)).cons(id(2), (1, x));
        let id = BinderId::at_byte;
        let innermost = (noted.by_name.get(key(slot.name))).filter(|s| s.name == slot.name)?;
        let later = s4.cons(BinderId::at_byte(20), 6);
        let level = u64::from(slot.level);
        let mut all = self.by_id.values();
        let noted = match (&self.noted, value.level_and_name()) {
        let noted = self.noted.as_ref()?;
        let noting = || Surface::<(u32, super::Name)>::noting_names();
        let nth = self.by_id.inserts();
        let outer = self.by_level.get(level).is_some();
        let outer_may_do = noting().cons(id(1), (0, y)).cons(id(2), (0, x));
        let s = Surface::default().cons(written, 1).cons(generated, 2);
        let s0: Surface<u32> = Surface::default();
        let s1 = s0.cons(a, 1);
        let s2 = s1.cons(BinderId::NONE, 2);
        let s3 = s2.cons(b, 3);
        let s4 = s3.cons(c, 4);
        let Some((slot, outer)) = noted.by_level.get(u64::from(level)) else {
        let told = |name, byte| Some(Some((name, id(byte))));
        let two = noting().cons(id(1), (0, x)).cons(id(2), (1, y));
        let unnameable = noting().cons(BinderId::generated(1), (0, x));
        level: u32,
        n: u32,
        Noted {
        self.by_id.get(id.key()).map(|(_, _, v)| v)
        self.by_id.values()
        Surface {
        Surface {
        Surface {
        Surface {
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        };
        };
    #[cfg(debug_assertions)]
    #[should_panic(expected = "an earlier binding of it is still in scope")]
    #[test]
    #[test]
    #[test]
    #[test]
    ) -> Option<Option<(Name, BinderId)>> {
    /// [`Self::innermost_first`], each with its id.
    /// `id` must not be in scope already: a binder left over from a scope that
    /// `None` unless this surface descends from [`Surface::noting_names`] with no id bound twice
    /// `Some(None)`: the level has no slot that a text can name, or it has one, which is a `_` (`blank`) or whose name an inner slot at a
    /// A binder is found by its id, before and after every slot is mapped; a slot bound under no id is
    /// A debug build panics where an id that is still bound is bound again.
    /// A generated binder and a written one are two binders, whatever their numbers.
    /// An empty surface that notes the names of the slots that come into scope, so that [`Surface::named_at`] can answer.
    /// by [`key`]
    /// each binder with a number that orders them: of two, the one bound later has the larger
    /// Every binder in scope, in no order, each after the number that orders them: of two, the inner has the
    /// Every binder in scope, INNERMOST FIRST: the last bound first, wherever their names are
    /// every variable: it sorts.)
    /// first, which is last bound first.
    /// for reach, a slot is re-bound by a split or a restarted context's binders are named; not at
    /// has ended would silently answer uses of `id`. A debug build panics; others replace the old one.
    /// larger.
    /// level below `n` has. `None`: what is noted cannot tell, and the caller goes through every binder. That is so if nothing is
    /// not kept; an older version still answers what it answered; and the binders come innermost
    /// noted; if the level's innermost slot does not count and an outer one might; or if what has its name stands at no level below `n`.
    /// The binder `id` comes into scope as `value`. A slot bound under [`BinderId::NONE`] is a slot no
    /// variable of the scoped tree can name: nothing is kept of it.
    /// What `Cx::writable_in` gives at `level` in a context of `n` levels, but that the caller looks whether the level is hidden.
    /// What binder `id` is bound to here.
    /// What is told from the names noted, and each case in which it is not ([`Surface::named_at`]).
    /// with each: whether an outer noted slot stands at the same level
    /// written. (Read when a goal is shown, a name is checked
    antt_terms::store::FixedState::default().hash_one(name)
    by_id: IdMap<(u32, BinderId, T)>,
    by_level: IdMap<(NotedSlot, bool)>,
    by_name: IdMap<NotedSlot>,
    fn a_binder_is_found_by_its_id() {
    fn a_generated_id_is_no_place() {
    fn an_id_bound_again_while_it_is_bound_is_caught() {
    fn clone(&self) -> Self {
    fn default() -> Self {
    fn level_and_name(self) -> Option<(u32, Name)>;
    fn the_names_noted_tell_the_innermost_slot_or_that_they_cannot() {
    fn with(&self, slot: NotedSlot) -> Noted {
    id: BinderId,
    impl super::Slot for (u32, super::Name) {
    impl super::Slot for u32 {
    level: u32,
    name: Name,
    noted: Option<Rc<Noted>>,
    nth: u32,
    pub(super) fn by_id(&self, id: BinderId) -> Option<T> {
    pub(super) fn cons(&self, id: BinderId, value: T) -> Self {
    pub(super) fn innermost_first(&self) -> Vec<T> {
    pub(super) fn innermost_first_by_id(&self) -> Vec<(BinderId, T)> {
    pub(super) fn named_at(
    pub(super) fn noting_names() -> Self {
    pub(super) fn numbered(&self) -> Vec<(u32, BinderId, T)> {
    use crate::ast::BinderId;
    use std::hash::BuildHasher;
    use super::Surface;
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
#[cfg(test)]
#[derive(Clone, Copy)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The context's record of the scoped tree's binders in scope: a persistent map from a binder's id to
//! unless the names are noted ([`Surface::noting_names`]).
//! what the context knows of it. Two pointers, the second `None`
/// A slot that a text can name ([`BinderId::nameable`]), with its number among the binders.
/// can be told without going through every binder in scope.
/// For each name and for each level the innermost slot that a text can name, kept as the slots come into scope, so that a blank's names
/// One-to-one on `Name`s with today's hasher. [`Surface::named_at`] does not rely on that.
/// What a slot says of the variable that it names, if it names one.
fn key(name: Name) -> u64 {
impl Noted {
impl<T: Copy> Default for Surface<T> {
impl<T: Slot> Surface<T> {
impl<T> Clone for Surface<T> {
mod tests {
pub(super) struct Surface<T> {
pub(super) trait Slot: Copy {
struct Noted {
struct NotedSlot {
use antt_terms::syntax::Name;
use crate::ast::BinderId;
use std::rc::Rc;
use super::idmap::IdMap;
}
}
}
}
}
}
}
}
}
}
