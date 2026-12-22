










                        parts, labels: its, ..
                    _ => None,
                    Pat::Tuple {
                    } => its.part(parts, labels.step(k)),
                .collect()
                .find(|p| which(p));
                .flat_map(|a| a.open_at(slot))
                .iter()
                .map(|p| match p {
                held_to_the_declaration(s, f, st, slot, data, ty, &declared, alive)?;
                let declared = s.declared(data, at);
                let declared = st.asked(declared, s, by(Premise::Declared), &about, at)?;
                let fits = |a| writes_a_constructor(a, slot) || has_nothing_open(a, slot);
                let ty = variable.bound.ty;
                return Ok(Next::Split { x, at });
                Some((x, st.label.row(slot).held.as_held().1?, matched_there(slot)))
                writes_a_constructor(&alive[0], slot) && alive.iter().all(fits)
                })
            (column.iter())
            .collect(),
            .collect(),
            .collect(),
            .collect();
            .expect("a direct slot's variable is live (4.2)")];
            .filter(|&a| !writes_a_constructor(a, slot) && !has_nothing_open(a, slot))
            .filter(|&a| has_nothing_open(a, slot))
            .filter(|&a| writes_a_constructor(a, slot))
            .filter(|_| a.open_at(slot).all(is_tuple))
            .filter_map(|&(x, slot)| {
            .iter()
            .iter()
            .iter()
            .map(|a| clause_at(f, a.clause))
            .map(|a| clause_at(f, a.clause))
            .map(|a| clause_at(f, a.clause))
            .next()
            .position(x)
            // 8.1).
            // Whether the head form is the one that the node wants is the node's own premise (5.1,
            _ => all.len(),
            _ => return Err(at_a_pretype(s, st, alive, slot, entry)),
            _ => return Ok(Next::Open { x, at }),
            _ if split => return Ok(Next::Split { x, at }),
            clauses,
            continue;
            continue;
            Entry::Variable(variable) if !variable.sort.is_pretype() => variable,
            false => in_every(slot),
            Formed::Data { sort: data, .. } if split => {
            head,
            head,
            labeled,
            let first = alive
            let why = no_head_form(st.tell(entry), variable.bound.typed(), at, written);
            let written = (split, first.is_some_and(is_labeled));
            names,
            pattern,
            pattern,
            return true;
            scrutinee: subject,
            slot: subject,
            Some(0) => usize::from(takes.is_a_copy()),
            some(is_tuple) && !some(is_con) && !(by_the_first && has_nothing_open(&alive[0], slot));
            st.refused(s, why, at)
            takes.copied.contains(&slot) || alive.iter().any(|a| a.open_at(slot).any(is_con))
            true => {
            whole_from,
            x,
            x,
            }
            }
            })
        && let Some(&(_, slot)) = one.names.iter().find(|(name, _)| *name == y)
        && let Some(y) = st.label.row(slot).own
        && st.variable(y).is_some()
        .collect();
        .expect("the first clause has an unsolved constraint");
        .filter(|&slot| alive.iter().any(|a| a.open_at(slot).next().is_some()))
        .find(|&slot| !has_nothing_open(&alive[0], slot))
        .in_order()
        .into_iter()
        .label
        // 15.5 (a): "refused from the text and the sort".
        // over for its type (4.5).
        // The column is taken by the text. A type with no head form refuses where it is asked: no column is passed
        /// The absurd clause's span.
        /// The first constructor pattern there.
        /// The first pattern that asks for it.
        /// x.
        /// x.
        /// y.
        a.open_at(slot)
        at: T::At,
        at: T::At,
        at: T::At,
        column: slot.0,
        entry: st.tell(entry),
        if !split && !opening {
        if column.iter().all(|p| is_con(p)) {
        let (head, _) = st.formed(s, variable.bound.ty, by(Premise::TypeHead), at, |s| {
        let about = [variable.bound.typed()];
        let at = clause(f, second.clause).at;
        let at = first_at(alive, slot, which).expect("some clause has such a pattern there");
        let by = |premise| Asked::new(Rule::Column, premise);
        let clauses = all.iter().map(|a| clause_at(f, a.clause)).collect();
        let entry = &st.delta[st
        let matched_there = |slot| {
        let names = (takes.names.iter())
        let opening =
        let part = |k: usize| -> Option<Vec<&Pat<T>>> {
        let Pat::Tuple { parts, labels, .. } = column[0] else {
        let some = |which: fn(&_) -> bool| alive.iter().any(|a| a.open_at(slot).any(which));
        let split = match by_the_first {
        let stays = !(matched && a.is_a_copy());
        let variable = match entry {
        let which: fn(&_) -> bool = if split { is_con } else { is_tuple };
        let whole_from = match first {
        let why = Why::Overlap {
        let x = (st.label.row(slot).own).expect("4.7 has left no constraint at an indirect slot");
        match head {
        matched |= a.open.is_empty();
        pattern,
        return Err(st.refused(s, why, at).into());
        return Err(super::missing(s, f, st, f.at, false).into());
        return Ok(Next::Absurd { y, at: text.at });
        return solved(s, f, st, alive);
        stays
        todo.extend((0..parts.len()).filter_map(part));
        Why::ExpectedRecord {
        Why::NotData {
        with_a_constructor: alive
        with_a_tuple: alive
        with_a_variable: alive
        x: T::Var,
        x: T::Var,
        y: T::Var,
        || !(open.iter()).any(|&slot| in_every(slot) || within_tuples(alive, slot));
        }
        }
        }
        }
        }
        })?;
        };
        };
        };
        };
        };
        };
        };
    (split, labeled): (bool, bool),
    // (8.1: tuples of no part come last, when the other patterns have told their types)
    // 4.8: the WHOLE body is `elim y [ ]`, "y a pattern variable of that clause whose slot is direct
    // None qualifies: wherever the first clause has a pattern, a tuple stands beside a constructor.
    // that value IS a live variable".
    // The open columns, in their order (4.2).
    // when the clause is alone and solved". With an indirect slot the clause is a leaf, "also where
    /// A leaf (4.4), of this clause.
    /// A split of the column's variable (4.5, first bullet).
    /// An absurd split (4.8).
    /// An opening (4.5, second bullet; 4.7, row 6).
    Absurd {
    alive.retain(|a| {
    alive: &[Alive<S::T>],
    alive: &[Alive<S::T>],
    alive: &[Alive<S::T>],
    alive: &mut Vec<Alive<S::T>>,
    entry: &Entry<S::T>,
    Err(st.refused(s, why, at).into())
    f: &Function<S::T>,
    f: &Function<S::T>,
    f: &Function<S::T>,
    false
    for &slot in &open {
    if alive.iter().all(|a| a.open.is_empty()) {
    if let Body::ElimOfNoCase(y) = text.body
    if let Some(all @ [takes, second, ..]) = first.map(|first| &alive[first..]) {
    if split {
    Leaf(Alive<T>),
    let (x, head) = (Some(x), HeadKind::Stuck);
    let at = first_at(alive, slot, |_| true).expect("the column is open");
    let at_the_slot = (alive.iter()).map(|a| {
    let by_the_first = alive.len() == 1
    let first = alive.iter().position(|a| a.open.is_empty());
    let has_nothing_open = |a: &Alive<S::T>, slot: Slot| a.open_at(slot).next().is_none();
    let in_every = |slot| alive.iter().all(|a| writes_a_constructor(a, slot));
    let mut matched = false;
    let mut open: Vec<Slot> = st
    let mut todo: Vec<Vec<&Pat<T>>> = at_the_slot.collect::<Option<_>>().into_iter().collect();
    let pattern = first_at(alive, slot, |_| true).expect("the column is open");
    let slot = (open.iter().copied())
    let Some(one) = alive.first() else {
    let text = clause(f, one.clause);
    let why = Why::NotExactSplit {
    let why = Why::PatternAtAPretype {
    let writes_a_constructor = |a: &Alive<S::T>, slot: Slot| a.open_at(slot).any(is_con);
    Ok(())
    Ok(Next::Leaf(one.clone()))
    Open {
    open.sort_by_key(|&slot| alive.iter().all(|a| a.open_at(slot).all(has_no_part)));
    pattern: T::At,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    slot: Slot,
    Split {
    st.refused(s, why, pattern).into()
    st: &State<S::T>,
    st: &State<S::T>,
    st: &State<S::T>,
    st: &State<S::T>,
    subject: Typed<T::V>,
    while let Some(column) = todo.pop() {
    without_the_copies_behind_a_match(alive);
    x: WhyEntry<T>,
    {
    }
    }
    }
    }
    }
    }
    } else {
    });
    });
    },
    },
    },
    };
    };
    };
) -> Ended<S::T, S::Here> {
) -> Made<S, ()> {
) -> Made<S, Next<S::T>> {
) -> Made<S, Next<S::T>> {
) -> Why<T> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What a node is: a leaf (4.4), the column (4.5), the absurd clause (4.8).
/// 15.5 (a): a constructor or tuple pattern at an entry at a pretype, or at a dimension.
/// 4.4, 4.5 and 4.8's absurd clause, at a state at which 4.7 has been applied: every unsolved
/// 4.4: behind a clause whose constraints are all solved, a copy is not alive.
/// 4.4: the first clause whose constraints are all solved takes the case. A later clause that is no copy is refused.
/// 5.1's or 8.1's refusal of a variable whose type has no head form: `NotData` where the clauses write
/// constraint stands at a direct slot.
/// constructors, `ExpectedRecord` where they write a tuple.
/// is 4.8's missing case.
/// The one clause alive has all its constraints solved: a leaf or an absurd split (4.4, 4.8). With no clause alive it
/// What the node at a state is (4.3), before 11.3 is asked.
/// Whether every clause has a tuple at `slot`, and at some place within them a constructor.
fn at_a_pretype<S: Sem>(
fn no_head_form<T: Types>(
fn solved<S: Sem>(
fn within_tuples<T: Types>(alive: &[Alive<T>], slot: Slot) -> bool {
pub(super) enum Next<T: Types> {
pub(super) fn first_match<S: Sem>(
pub(super) fn next<S: Sem>(
pub(super) fn without_the_copies_behind_a_match<T: Types>(alive: &mut Vec<Alive<T>>) {
use crate::judge::Formed;
use crate::sem::{Asked, Premise, Rule, Sem, Typed, Types};
use crate::state::{Entry, Slot, State};
use crate::text::{Body, Function, Pat};
use crate::why::{Ended, HeadKind, Made, Why, WhyEntry};
use super::cases::held_to_the_declaration;
use super::{Alive, clause, clause_at, first_at, has_no_part, is_con, is_labeled, is_tuple};
}
}
}
}
}
}
}
}
