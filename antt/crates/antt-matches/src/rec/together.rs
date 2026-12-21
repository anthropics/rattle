// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Functions declared together (11.9).
//!
//! The data type's parameters that the members bind as arguments are bound once for the block; each member
//! generalizes ALL its other arguments. So the methods, or the step, name nothing of any member's own
//! telescope, every member's term can carry them, and a sibling's call wants nothing of the sibling's
//! telescope but its shape.

use std::collections::{BTreeSet, HashMap, hash_map};
use std::convert::Infallible;
use std::rc::Rc;

use super::descent::{self, InClause, Reads};
use super::{AtData, at_data, reach};
use crate::deriv::{NodeAt, Split};
use crate::judge::{Head, LivesBefore};
use crate::sem::{
    Ask, Asked, Bound, Client, Declared, ElimHead, Hint, Lv, Open, Premise, Rule, SegEntry, Sem,
    Sort, Subject, Tele, TeleOf, Tm, TypeHead, Typed, Types, V, Var,
};
use crate::split::{self, Case};
use crate::state::{
    Cube, CubeOrigin, Down, Entry, Label, Member, Present, Standing, State, Variable,
};
use crate::stop::{Asking, finish};
use crate::text::{CallId, Form, Function, Pat, PatPlace, Pool, Unserved};
use crate::tree::{self, Alive};
use crate::why::{
    Across, Bar, Barred, CallAt, Column, Descent, Ended, Made, MutualWhy, Pulls, Why,
};
use crate::{depend, faces, judge, lower};

/// The functions of a `mutual` block, compiled together: one term for each, in the block's order.
/// [`crate::tree::compile_block`] calls it. One function alone goes by 11.3.
pub fn together<S: Sem>(s: &mut S, block: &[Function<S::T>]) -> Made<S, Vec<Tm<S>>> {
    let first = match block {
        [] => return Ok(Vec::new()),
        [alone] => return Ok(vec![tree::compile(s, alone)?]),
        [first, ..] => first,
    };
    for f in block {
        tree::held_to_the_grammar(s, Form::Clauses, f)?;
    }
    with_every_root(s, block, Vec::new()).map_err(|ended| match ended {
        // A stop that no rule beneath has settled is settled here, with the root for its rule (19.7).
        Ended::Stopped(stop) => {
            let asking = Asking::of(Asked::new(Rule::Root, Premise::Guard), Vec::new());
            finish(s, stop, asking, Label::empty(Form::Clauses), first.at).into()
        }
        refusal @ Ended::Refused(_) => refusal,
    })
}

/// A member at its root (3.8).
struct Root<'f, T: Types> {
    f: &'f Function<T>,
    st: State<T>,
    /// Δᵢ as 3.8 made it: what the member's term binds.
    telescope: Vec<Entry<T>>,
    alive: Vec<Alive<T>>,
}

/// Every member's root is made, each in a scope within the last one's: the motives are wanted before any
/// case is compiled, and each is stated over its own member's binders. To a member's term the other members'
/// binders are a dead surplus of the context: it names none of them.
fn with_every_root<'f, S: Sem>(
    s: &mut S,
    block: &'f [Function<S::T>],
    mut roots: Vec<Root<'f, S::T>>,
) -> Made<S, Vec<Tm<S>>> {
    // The recursion goes as deep as the block has members.
    s.probe_stack();
    let Some(f) = block.get(roots.len()) else {
        return at_the_roots(s, roots);
    };
    s.scope(|s| {
        let st = State::initial(s, Form::Clauses, f)?;
        roots.push(Root {
            f,
            telescope: st.delta.clone(),
            alive: tree::at_the_root(&st, f),
            st,
        });
        with_every_root(s, block, roots)
    })
}

/// The rule and premise under which the text and the declarations are read (11.9.1, 11.9.2).
const TEXT: Asked = Asked {
    rule: Rule::Search,
    premise: Premise::Declared,
};

/// A column that may be a member's recursion variable (11.9.2, 1).
struct Eligible<T: Types> {
    /// Its position in Δᵢ.
    position: usize,
    place: PatPlace<T>,
    data: AtData<T>,
    /// It is the first at which every clause writes a constructor.
    splits: bool,
}

/// A column at which some clause of a member writes a constructor, and which 11.9.2, 1 leaves out. It is kept for the refusal's
/// sake alone (11.9.2, 3).
struct LeftOut<T: Types> {
    /// Its position in Δᵢ.
    position: usize,
    place: PatPlace<T>,
    /// X's declaration, where the type was asked and is a data type.
    declared: Option<Rc<Declared<T>>>,
    /// What bars it, whatever the calls do. None: a call in the member's own clauses cannot descend from it, and its type was
    /// not asked.
    bar: Option<Bar>,
}

/// 11.9.2, 1: first the leftmost column at which every clause of fᵢ writes a constructor and whose type
/// has a head form at a data type; then, in Δᵢ's order, each other column at which some clause writes a
/// constructor, whose type has such a head form, and whose X has a `Below`. Any other is passed over, as in
/// 11.3, 3. A column of tuples is passed over too, and is opened beneath the node.
///
/// The text is read before the type is asked: a column from which some call in fᵢ's clauses descends at no X (and,
/// a call of fᵢ itself, does not repeat) can be in no tuple (11.9.2, 2), and its type is not asked.
///
/// Where the type is a data type, the patterns at the column are held to its declaration at once ([`held_to_its_type`]).
///
/// With them: the other columns at which some clause writes a constructor, each with why it is left out.
fn eligible<S: Sem>(
    s: &mut S,
    root: &Root<'_, S::T>,
) -> Made<S, (Vec<Eligible<S::T>>, Vec<LeftOut<S::T>>)> {
    let (f, st) = (root.f, &root.st);
    let (mut first, mut others, mut left) = (None, Vec::new(), Vec::new());
    for (position, entry) in st.delta.iter().enumerate() {
        let Some((y, place)) = entry
            .as_variable()
            .and_then(|y| Some((y, y.place.clone()?)))
        else {
            continue;
        };
        let mut writing = 0;
        for clause in &f.clauses {
            let pattern = descent::pattern_at(s, f, clause, &place, clause.at);
            if let Some(descent::Written::Pat(p)) = st.asked(pattern, s, TEXT, &[], clause.at)?
                && descent::is_a_constructors(p)
            {
                writing += 1;
            }
        }
        if writing == 0 {
            continue;
        }
        let mut leave_out = |place, declared, bar| {
            left.push(LeftOut {
                position,
                place,
                declared,
                bar,
            })
        };
        if !every_call_may_descend_from(s, root, &place)? {
            leave_out(place, None, None);
            continue;
        }
        let Some(data) = at_data(s, st, y, f.at)? else {
            leave_out(place, None, Some(Bar::NoDataType));
            continue;
        };
        held_to_its_type(s, root, y, data.sort, &data.declared)?;
        let in_every_clause = writing == f.clauses.len();
        match data.declared.below {
            Open::ClosedByShape(closed_by) if first.is_some() || !in_every_clause => {
                let bar = Bar::NoBelow {
                    closed_by,
                    in_every_clause,
                };
                leave_out(place, Some(data.declared), Some(bar));
            }
            Open::Open | Open::ClosedByShape(_) => {
                let splits = first.is_none() && in_every_clause;
                let column = Eligible {
                    position,
                    place,
                    data,
                    splits,
                };
                match splits {
                    true => first = Some(column),
                    false => others.push(column),
                }
            }
        }
    }
    Ok((first.into_iter().chain(others).collect(), left))
}

/// 4.6 and 18.7 at the column `y`, whose type is the data type `sort`. A lone function's column is held to them where 4.5 takes it. A block
/// chooses its columns itself, and in the form `ind` it splits them itself (11.9.6).
fn held_to_its_type<S: Sem>(
    s: &mut S,
    root: &Root<'_, S::T>,
    y: &Variable<S::T>,
    sort: Sort<S>,
    declared: &Declared<S::T>,
) -> Made<S, ()> {
    let (f, st, y) = (root.f, &root.st, y.bound);
    let slot = (st.label.slot_of(y.var)).expect("at a root each column is its own variable");
    // (a tuple there is refused beneath the node, as a lone function's is)
    for one in (root.alive.iter()).filter(|one| one.open_at(slot).all(tree::is_con)) {
        let one = std::slice::from_ref(one);
        tree::held_to_the_declaration(s, f, st, slot, sort, y.ty, declared, one)?;
    }
    Ok(())
}

/// By the text and the declarations alone: whether each call in fᵢ's clauses descends from `place`, to some column of
/// its callee's, at the data type of some candidate of the pattern there; or, a call of fᵢ itself, repeats at it.
fn every_call_may_descend_from<S: Sem>(
    s: &mut S,
    root: &Root<'_, S::T>,
    place: &PatPlace<S::T>,
) -> Made<S, bool> {
    let (f, st) = (root.f, &root.st);
    for c in descent::all_calls(f) {
        let at = c.call.at;
        let to: Vec<Reads<'_, S::T>> = if c.call.of == f.id {
            vec![st.asked(descent::reads(s, f, c, place), s, TEXT, &[], at)?]
        } else {
            let mut across = Vec::new();
            for column in 0..c.call.args.len() {
                let reads = descent::reads_across(s, f, c, place, column);
                across.push(st.asked(reads, s, TEXT, &[], at)?);
            }
            across
        };
        let mut may = false;
        for reads in to {
            may |= match reads {
                Reads::Repeats => true,
                Reads::Neither => false,
                Reads::Other { r, p } => {
                    let part = descent::a_part_by_some_candidate(s, r, p, at);
                    st.asked(part, s, TEXT, &[], at)?
                }
            };
        }
        if !may {
            return Ok(false);
        }
    }
    Ok(true)
}

/// What a call of the block does with respect to a pair of recursion variables (11.9.1).
enum Does<T: Types> {
    /// It descends from yᵢ to yₖ: by these steps, the part applied to so many arguments.
    Descends(Vec<Down<T>>, usize),
    /// A member's call of itself repeats at yᵢ.
    Repeats,
    Neither,
}

/// A call of fₖ in a clause of fᵢ, held to yᵢ and yₖ. With k = i it is 11.2's "descends" and "repeats".
fn does<S: Sem>(
    s: &mut S,
    caller: &Root<'_, S::T>,
    c: InClause<'_, S::T>,
    from: &Eligible<S::T>,
    to: &Eligible<S::T>,
    own: bool,
) -> Made<S, Does<S::T>> {
    let (st, at) = (&caller.st, c.call.at);
    let reads = if own {
        descent::reads(s, caller.f, c, &from.place)
    } else {
        descent::reads_across(s, caller.f, c, &from.place, to.place.column)
    };
    Ok(match st.asked(reads, s, TEXT, &[], at)? {
        Reads::Repeats => Does::Repeats,
        Reads::Neither => Does::Neither,
        Reads::Other { r, p } => {
            let part = descent::proper_part(s, &from.data.declared, r, p, at);
            match st.asked(part, s, TEXT, &[], at)? {
                Some((steps, applied)) => Does::Descends(steps, applied),
                None => Does::Neither,
            }
        }
    })
}

/// The first choice of one number below `sizes[m]` for each member m, lexically, member 1 slowest, no beginning of which has a
/// clash. A beginning is asked once the shorter ones have none, so `clash` has its last number to judge: it gives the earlier
/// member whose number rules the last one out, or the last itself if it fails alone. It is told whether the search has gone back
/// yet: from then on the text's size does not bound the search, and `clash` is to count its steps.
fn first_choice<E>(
    sizes: &[usize],
    mut clash: impl FnMut(&[usize], bool) -> Result<Option<usize>, E>,
) -> Result<Option<Vec<usize>>, E> {
    // A member with nothing to choose from: there is no choice, and nothing is asked.
    if sizes.contains(&0) {
        return Ok(None);
    }
    let mut chosen: Vec<usize> = Vec::new();
    // For each member: the earlier ones whose present numbers have ruled out a number of its own.
    let mut blamed = vec![BTreeSet::new(); sizes.len()];
    // The number to try next for the member after those chosen.
    let mut next = 0;
    let mut gone_back = false;
    while chosen.len() < sizes.len() {
        let member = chosen.len();
        if next < sizes[member] {
            chosen.push(next);
            match clash(&chosen, gone_back)? {
                None => next = 0,
                Some(with) => {
                    blamed[member].extend((with < member).then_some(with));
                    chosen.pop();
                    next += 1;
                }
            }
            continue;
        }
        // This member's numbers have run out, and will again until one of those that it blames has another. So back to the last
        // of them, which takes over the blame on the others.
        let mut others = std::mem::take(&mut blamed[member]);
        let Some(back) = others.pop_last() else {
            return Ok(None);
        };
        blamed[back].append(&mut others);
        blamed[back + 1..member].fill(BTreeSet::new());
        next = chosen[back] + 1;
        chosen.truncate(back);
        gone_back = true;
    }
    Ok(Some(chosen))
}

/// 11.9.2, 2: the first tuple, lexically in the members' orders of columns, member 1 slowest, under which each call of a sibling
/// descends and a member's own descends or repeats. It reads text, declarations, and head forms that hold; no "no" of a
/// judgment moves it on.
fn first_tuple<S: Sem>(
    s: &mut S,
    roots: &[Root<'_, S::T>],
    columns: &[Vec<Eligible<S::T>>],
) -> Made<S, Option<Vec<usize>>> {
    // (each call, with its caller, at the later of its two members)
    let mut calls = vec![Vec::new(); roots.len()];
    for (i, root) in roots.iter().enumerate() {
        for c in descent::all_calls(root.f) {
            calls[i.max(c.call.of.0 as usize)].push((i, c));
        }
    }
    let sizes: Vec<usize> = columns.iter().map(Vec::len).collect();
    let mut served = HashMap::new();
    first_choice(&sizes, |chosen, gone_back| {
        let calls = &calls[chosen.len() - 1];
        if gone_back {
            s.takes_steps(1 + calls.len());
        }
        for &(i, c) in calls {
            let k = c.call.of.0 as usize;
            let asked = (c.call.id, chosen[i], chosen[k]);
            if let hash_map::Entry::Vacant(answer) = served.entry(asked) {
                let (from, to) = (&columns[i][chosen[i]], &columns[k][chosen[k]]);
                answer.insert(match does(s, &roots[i], c, from, to, i == k)? {
                    Does::Descends(..) => true,
                    Does::Repeats => i == k,
                    Does::Neither => false,
                });
            }
            if !served[&asked] {
                return Ok(Some(i.min(k)));
            }
        }
        Ok(None)
    })
}

/// A column at which some clause of a member writes a constructor, as 11.9.2, 3's refusal reads it: an eligible one, or one
/// that was left out.
struct Candidate<'a, T: Types> {
    place: &'a PatPlace<T>,
    /// X's declaration, where it is in hand: "a proper part" is read at X there, and else at the data type of some candidate of
    /// the pattern's name.
    declared: Option<&'a Rc<Declared<T>>>,
    /// What bars it, whatever the calls do. None: it is **free**. (A column whose type was not asked is free. So there are no
    /// fewer choices of free columns than there are tuples, and what no such choice serves, no tuple serves.)
    bar: Option<Bar>,
}

/// A member's candidates, in Δᵢ's order.
fn candidates<'a, T: Types>(
    eligible: &'a [Eligible<T>],
    left: &'a [LeftOut<T>],
) -> Vec<Candidate<'a, T>> {
    let eligible = eligible.iter().map(|column| Candidate {
        place: &column.place,
        declared: Some(&column.data.declared),
        bar: None,
    });
    let left = left.iter().map(|column| Candidate {
        place: &column.place,
        declared: column.declared.as_ref(),
        bar: column.bar,
    });
    let mut all: Vec<Candidate<'a, T>> = eligible.chain(left).collect();
    all.sort_by_key(|column| column.place.column);
    all
}

/// A call of the block, with what it does at each candidate of its caller's (11.9.1).
struct Read<'f, T: Types> {
    /// The member in whose clause it stands, by its number in the block.
    caller: usize,
    c: InClause<'f, T>,
    /// It descends from this candidate of the caller's, by its number among them, to this column of the callee's.
    descends: Vec<(usize, usize)>,
    /// A member's call of itself repeats at these candidates.
    repeats: Vec<usize>,
}

impl<'f, T: Types> Read<'f, T> {
    fn callee(&self) -> usize {
        self.c.call.of.0 as usize
    }

    /// By the text and the declarations, as [`does`] and [`every_call_may_descend_from`] read them.
    fn of<S: Sem<T = T>>(
        s: &mut S,
        root: &Root<'_, T>,
        candidates: &[Candidate<'_, T>],
        caller: usize,
        c: InClause<'f, T>,
    ) -> Made<S, Read<'f, T>> {
        let (f, st, at) = (root.f, &root.st, c.call.at);
        let own = c.call.of == f.id;
        let (mut descends, mut repeats) = (Vec::new(), Vec::new());
        for (n, from) in candidates.iter().enumerate() {
            let columns = match own {
                true => from.place.column..from.place.column + 1,
                false => 0..c.call.args.len(),
            };
            for to in columns {
                let reads = match own {
                    true => descent::reads(s, f, c, from.place),
                    false => descent::reads_across(s, f, c, from.place, to),
                };
                let (r, p) = match st.asked(reads, s, TEXT, &[], at)? {
                    Reads::Repeats => {
                        repeats.push(n);
                        continue;
                    }
                    Reads::Neither => continue,
                    Reads::Other { r, p } => (r, p),
                };
                let part = match from.declared {
                    Some(x) => descent::proper_part(s, x, r, p, at).map(|part| part.is_some()),
                    None => descent::a_part_by_some_candidate(s, r, p, at),
                };
                if st.asked(part, s, TEXT, &[], at)? {
                    descends.push((n, to));
                }
            }
        }
        Ok(Read {
            caller,
            c,
            descends,
            repeats,
        })
    }

    /// 11.9.2, 2, of this call, under a choice of one candidate for each of the first members. While its caller or its callee has
    /// none yet: whether some candidate there could still serve it, so that a choice that cannot is given up at once.
    fn may_be_served(&self, candidates: &[Vec<Candidate<'_, T>>], chosen: &[usize]) -> bool {
        let from = chosen.get(self.caller);
        let to = chosen.get(self.callee());
        let to = to.map(|&to| candidates[self.callee()][to].place.column);
        let is_from = |n: &usize| from.is_none_or(|from| from == n);
        let descends =
            |(n, column): &(usize, usize)| is_from(n) && to.is_none_or(|to| to == *column);
        self.descends.iter().any(descends) || self.repeats.iter().any(is_from)
    }

    /// The call as [`Why::NoChoiceServes`] tells it.
    fn told(&self, roots: &[Root<'_, T>], candidates: &[Vec<Candidate<'_, T>>]) -> Pulls<T> {
        let bar_of_the_callees = |column: usize| {
            let candidate = (candidates[self.callee()].iter()).find(|c| c.place.column == column);
            candidate.map_or(Some(Bar::NoConstructor), |c| c.bar)
        };
        let across = |&(from, to): &(usize, usize)| {
            let from = &candidates[self.caller][from];
            Across {
                from: from.place.clone(),
                from_barred: from.bar,
                to: to as u32,
                to_barred: bar_of_the_callees(to),
            }
        };
        Pulls {
            call: CallAt::of(self.c.call),
            caller: roots[self.caller].f.id,
            descends: self.descends.iter().map(across).collect(),
        }
    }
}

/// Whether some choice of one free candidate for each member serves all of `calls`.
fn some_choice_serves<S: Sem>(
    s: &mut S,
    candidates: &[Vec<Candidate<'_, S::T>>],
    calls: &[&Read<'_, S::T>],
) -> bool {
    // (each call at both of its members)
    let mut at = vec![Vec::new(); candidates.len()];
    for call in calls {
        at[call.caller].push(call);
        at[call.callee()].push(call);
    }
    let sizes: Vec<usize> = candidates.iter().map(Vec::len).collect();
    let Ok(choice) = first_choice::<Infallible>(&sizes, |chosen, gone_back| {
        let last = chosen.len() - 1;
        if gone_back {
            s.takes_steps(1 + at[last].len());
        }
        if candidates[last][chosen[last]].bar.is_some() {
            return Ok(Some(last));
        }
        let unserved = (at[last].iter()).find(|call| !call.may_be_served(candidates, chosen));
        Ok(unserved.map(|call| call.caller.min(call.callee())))
    });
    choice.is_some()
}

/// A smallest set of the block's calls that no choice serves: no choice serves them all, and some choice serves them without any
/// one of them. It is the first call in the text that none serves alone. Where each call is served alone, it is what is left
/// when, from the text's end, each call is dropped without which the rest is still served by none.
fn a_smallest_set_that_none_serves<'r, 'f, S: Sem>(
    s: &mut S,
    candidates: &[Vec<Candidate<'_, S::T>>],
    calls: &'r [Read<'f, S::T>],
) -> Vec<&'r Read<'f, S::T>> {
    let mut alone = calls.iter();
    if let Some(call) = alone.find(|call| !some_choice_serves(s, candidates, &[call])) {
        return vec![call];
    }
    let mut kept: Vec<&Read<'f, S::T>> = calls.iter().collect();
    for n in (0..kept.len()).rev() {
        let mut without = kept.clone();
        without.remove(n);
        if !some_choice_serves(s, candidates, &without) {
            kept = without;
        }
    }
    kept
}

/// 11.9.2, 3's refusal. It tells the reason that holds, and stands where that reason is. It reads the text, the declarations, and what
/// [`eligible`] found: no type is asked that 11.9.2, 1 has not asked.
/// - A member with no free candidate has no recursion variable, whatever the calls do: [`Why::NoRecursionVariable`], at the
///   first such member.
/// - Else no choice of free candidates serves all the calls: a column that a call of its own member's cannot descend from is in
///   no such choice, and a choice of eligible columns is a tuple. So there is a smallest set of calls that none serves. One call
///   that descends nowhere: [`Why::NotStructural`]. Any other set: [`Why::NoChoiceServes`]. Both stand at the set's first call.
fn no_tuple<S: Sem>(
    s: &mut S,
    roots: &[Root<'_, S::T>],
    columns: &[Vec<Eligible<S::T>>],
    left: &[Vec<LeftOut<S::T>>],
) -> Made<S, Ended<S::T, S::Here>> {
    let candidates: Vec<Vec<Candidate<'_, S::T>>> = (columns.iter().zip(left))
        .map(|(eligible, left)| candidates(eligible, left))
        .collect();
    let barred = |of: &Vec<Candidate<'_, S::T>>| of.iter().all(|column| column.bar.is_some());
    if let Some(i) = candidates.iter().position(barred) {
        let (root, member) = (&roots[i], roots[i].f.id);
        let others = || roots.iter().filter(|other| other.f.id != member);
        let why = Why::NoRecursionVariable {
            member,
            barred: (candidates[i].iter())
                .filter_map(|column| {
                    Some(Barred {
                        place: column.place.clone(),
                        bar: column.bar?,
                    })
                })
                .collect(),
            calls: descent::all_calls(root.f).any(|c| c.call.of != member),
            called: others().any(|other| descent::all_calls(other.f).any(|c| c.call.of == member)),
        };
        return Ok(root.st.refused(s, why, root.f.at).into());
    }
    let mut calls = Vec::new();
    for (caller, root) in roots.iter().enumerate() {
        for c in descent::all_calls(root.f) {
            calls.push(Read::of(s, root, &candidates[caller], caller, c)?);
        }
    }
    let set = a_smallest_set_that_none_serves(s, &candidates, &calls);
    let first = *set.first().expect("no choice serves all the calls");
    let why = match set[..] {
        [alone] if alone.descends.is_empty() => Why::NotStructural {
            call: CallAt::of(alone.c.call),
            columns: (candidates[alone.caller].iter().enumerate())
                .map(|(n, column)| Column {
                    place: column.place.clone(),
                    does: match alone.repeats.contains(&n) {
                        true => Descent::Repeats,
                        false => Descent::Neither,
                    },
                    barred_by: None,
                })
                .collect(),
            passed: Vec::new(),
            bound_by_a_local_elim: alone.c.call.args.iter().any(descent::names_a_local),
        },
        _ => Why::NoChoiceServes {
            calls: set
                .iter()
                .map(|call| call.told(roots, &candidates))
                .collect(),
        },
    };
    Ok(roots[first.caller]
        .st
        .refused(s, why, first.c.call.at)
        .into())
}

/// A member with its recursion variable.
struct Chosen<'f, T: Types> {
    root: Root<'f, T>,
    y: Eligible<T>,
    /// What the member's own term hands to the shared term, where the block has a parameter column (11.9.6).
    outer: Outer<T>,
}

/// What a member's own term is written over, where the block has a parameter column: the member's binders as 3.8 made
/// them. The shared term is compiled over p̄ and over new binders for all the rest (11.9.4).
struct Outer<T: Types> {
    /// The member's own parameter columns, in p̄'s order.
    columns: Vec<T::Var>,
    /// ēᵢ as it stood over the member's own binders.
    indices: Vec<Typed<T::V>>,
    /// The root's state as it stood before the columns were moved. None: the block has no column, and nothing moved.
    root: Option<State<T>>,
    /// Each entry that the move bound again: its new key, and the entry as it stood.
    stood: Vec<(T::Var, Entry<T>)>,
}

impl<T: Types> Outer<T> {
    /// An entry of the member's state, as the member's own term names it.
    fn as_it_stood(&self, entry: &Entry<T>) -> Entry<T> {
        let stood = self.stood.iter().find(|(new, _)| *new == entry.key());
        stood.map_or_else(|| entry.clone(), |(_, old)| old.clone())
    }
}

/// A refusal of the whole block (11.9.3), told with the members and each yᵢ, at the first member's span.
fn refused_as_a_block<S: Sem>(
    s: &mut S,
    members: &[Chosen<'_, S::T>],
    which: MutualWhy<S::T>,
) -> Ended<S::T, S::Here> {
    refused_at_a_member(s, members, which, 0)
}

/// [`refused_as_a_block`], at the span of the member `stands_at`.
fn refused_at_a_member<S: Sem>(
    s: &mut S,
    members: &[Chosen<'_, S::T>],
    which: MutualWhy<S::T>,
    stands_at: usize,
) -> Ended<S::T, S::Here> {
    let why = Why::MutualBlock {
        members: members.iter().map(|m| m.root.f.id).collect(),
        variables: (members.iter())
            .map(|m| m.root.st.tell(&m.root.st.delta[m.y.position]))
            .collect(),
        which,
    };
    let member = &members[stands_at].root;
    member.st.refused(s, why, member.f.at).into()
}

/// How a parameter position is read in a member (11.9.3, 3).
enum Kind<T: Types> {
    /// (a) It lives before Δᵢ's first entry. With its WITNESS (17.3, 4), which names nothing of Δᵢ: the value as
    /// spelled may (`u : ⊤` lives before u), and the shared term stands outside every member's binders.
    Fixed(T::V),
    /// (b) It IS, up to η, this bare live variable of Δᵢ before yᵢ: a parameter column.
    Column(T::Var),
    /// (c) It is a term over parameter columns. With those that it adds, in the order in which they were found, each with the witness of its type; and
    /// with its own witness. The witnesses name columns alone.
    Over(Vec<(T::Var, T::V)>, T::V),
}

/// The witness of a yes (17.3, 4), which was said of p or of a type on which it hangs.
fn witness_in<S: Sem>(
    s: &mut S,
    root: &Root<'_, S::T>,
    yes: LivesBefore<S::T>,
    p: Typed<V<S>>,
) -> Made<S, V<S>> {
    let (st, span) = (&root.st, root.f.at);
    let witness = judge::witness(s, yes, Client::Parameters);
    let by = Asked::new(Rule::Search, Premise::Witness);
    match st.asked(witness, s, by, &[p], span)? {
        Ok(witnessed) => Ok(witnessed.witness()),
        Err(fault) => Err(st.refused(s, Why::Internal(fault), span).into()),
    }
}

/// 11.9.3, 3, in one member. `Err`: the position that is of no kind.
/// `columns`: the dimensions that the block shares.
fn kinds<S: Sem>(
    s: &mut S,
    m: &Chosen<'_, S::T>,
    mut columns: Vec<Var<S>>,
) -> Made<S, Result<Vec<Kind<S::T>>, u32>> {
    let (st, span) = (&m.root.st, m.root.f.at);
    let first = st.delta[0].key();
    let whole = judge::whole_from(st, first);
    let parameters = Asked::new(Rule::Search, Premise::Parameters);
    let witness_of = |s: &mut S, yes, p| witness_in(s, &m.root, yes, p);
    let mut kinds = Vec::new();
    for (position, p) in m.y.data.ps.iter().enumerate() {
        let of_no_kind = Ok(Err(position as u32));
        // (a)
        let fixed = judge::holds_before(s, *p, first, &whole);
        if let Some(yes) = st.asked(fixed, s, parameters, &[*p], span)? {
            kinds.push(Kind::Fixed(witness_of(s, yes, *p)?));
            continue;
        }
        let before_y = st.delta[..m.y.position].iter();
        let free: Vec<Var<S>> = (before_y.filter_map(|e| Some(e.as_variable()?.bound.var)))
            .filter(|x| !columns.contains(x))
            .collect();
        // (At a type with one element the value is not read, and adds no column.)
        let elements = judge::elements(s, p.ty);
        let mut found = Vec::new();
        if let Err(more_than_one) = st.asked(elements, s, parameters, &[*p], span)? {
            // (b)
            let head = judge::value_head(s, p.value, &more_than_one);
            let by = Asked::new(Rule::Search, Premise::ValueHead);
            if let Head::Variable(x) = st.asked(head, s, by, &[*p], span)?
                && free.contains(&x)
            {
                kinds.push(Kind::Column(x));
                columns.push(x);
                continue;
            }
            let hangs_on =
                depend::those_it_hangs_on(s, st, Subject::Value(*p), free.clone(), &columns);
            found = st.asked(hangs_on, s, parameters, &[*p], span)?;
        }
        // (c). Each new column's type names columns alone, those before it in Δᵢ; then so does the value.
        let mut types = Vec::new();
        for x in free.into_iter().filter(|x| found.contains(x)) {
            let ty = st.variable(x).expect("a live variable").bound.ty;
            let under = judge::all_but(st, &columns);
            let lives = judge::type_lives_before(s, ty, first, parameters, &under);
            let Ok(yes) = st.asked(lives, s, parameters, &[*p], span)? else {
                return of_no_kind;
            };
            types.push((x, witness_of(s, yes, *p)?));
            columns.push(x);
        }
        types.sort_by_key(|(x, _)| found.iter().position(|y| x == y));
        let under = judge::all_but(st, &columns);
        let lives = judge::holds_before(s, *p, first, &under);
        let Some(yes) = st.asked(lives, s, parameters, &[*p], span)? else {
            return of_no_kind;
        };
        kinds.push(Kind::Over(types, witness_of(s, yes, *p)?));
    }
    Ok(Ok(kinds))
}

/// 11.9.4: a member's parameter columns are moved to the front of its Δ, each under the block's one binder for
/// its position. They stay live, and each slot stays direct: the state is a lone function's, with p̄ for the
/// entries before its reach. **All the rest of Δᵢ is bound again,** each entry at its type over p̄ and the new binders
/// so far: an entry that is typed over a column would else keep a binder that was made at the old type, and the state
/// would be no telescope (3.9). The member's own term is written over the binders as they stood ([`Outer`]).
fn under_the_shared_binders<S: Sem>(
    s: &mut S,
    m: &mut Chosen<'_, S::T>,
    shared: &[SegEntry<S::T>],
) -> Made<S, ()> {
    let span = m.root.f.at;
    let y = m.root.st.delta[m.y.position].key();
    m.outer.root = Some(m.root.st.clone());
    m.root.st.leaves_before(y, &[]);
    m.root.st.label.reached = true;
    let (mut puts, mut front) = (Vec::new(), Vec::new());
    for (column, p) in m.outer.columns.iter().zip(shared) {
        let (var, value) = match p {
            SegEntry::Variable(p) => (p.var, p.value),
            SegEntry::Cube(dims) => dims[0],
        };
        let was = m.root.st.take_out_to(*column, var);
        front.push(match (was.expect("a column is live"), p) {
            (Entry::Variable(was), SegEntry::Variable(p)) => {
                Entry::Variable(Variable { bound: *p, ..was })
            }
            (Entry::Cube(was), SegEntry::Cube(dims)) => Entry::Cube(Cube {
                dims: dims.clone(),
                ..was
            }),
            _ => unreachable!("a binder is of its column's kind"),
        });
        puts.push((*column, value));
    }
    let rest: Vec<Var<S>> = m.root.st.delta.iter().map(Entry::key).collect();
    let by = Asked::new(Rule::Search, Premise::Carrying);
    let again = m.root.st.bind_again(s, puts, &[], &rest, by);
    let again = m.root.st.asked(again, s, by, &[], span)?;
    m.root.st.insert(0, front);
    let new_keys = again.new.iter().map(Entry::key);
    m.outer.stood = new_keys.zip(again.old).collect();
    let (y, _) = (m.outer.stood.iter())
        .find(|(_, old)| old.key() == y)
        .expect("yᵢ is no parameter column");
    let y = *y;
    m.y.position = m.root.st.position(y).expect("it was bound again just now");
    let variable = (m.root.st.variable(y)).expect("yᵢ is a variable").clone();
    m.y.data =
        at_data(s, &m.root.st, &variable, span)?.expect("a head form is kept by a substitution");
    Ok(())
}

/// The block with every member's root in scope: the recursion variables are chosen (11.9.2), the block's premises
/// are asked (11.9.3), the parameter columns are bound once (11.9.4), each member's node and motive are made (11.9.5),
/// and the terms are emitted (11.9.6).
fn at_the_roots<S: Sem>(s: &mut S, roots: Vec<Root<'_, S::T>>) -> Made<S, Vec<Tm<S>>> {
    let mut members = choose(s, roots)?;
    let (shared, columns) = premises_on_the_variables(s, &members)?;
    for (m, columns) in members
        .iter_mut()
        .zip(columns)
        .filter(|_| !shared.is_empty())
    {
        m.outer.columns = columns;
        under_the_shared_binders(s, m, &shared)?;
    }
    // 11.9.6: by `rec_below`, unless there is none, or every call goes one constructor down from what its member matches first: (i) at one data type, (ii) at the sorts of a `mutual` signature.
    let declared = &members[0].y.data.declared;
    let signature = declared.signature.clone();
    let by_hypotheses = declared.below != Open::Open
        || match declared.mutual() {
            true => members.iter().all(|m| m.y.splits) && every_call_is_one_deep(s, &members)?,
            false => one_deep_at_the_first_match(s, &members)?,
        };
    let form = match by_hypotheses {
        true => reach::Form::Ind,
        false => reach::Form::Rec,
    };
    let nodes = nodes_of(s, &members, form, shared.len())?;
    let made = at_their_nodes(s, members, nodes, form)?;
    match form {
        reach::Form::Rec => by_one_recursion(s, made, &signature, &shared),
        reach::Form::Ind => by_the_eliminators(s, made, &signature, &shared),
    }
}

/// 11.9.6 (i): whether a block at one data type can do without `rec_below`. The type has no index; every call descends one constructor deep; and yᵢ is what
/// each member matches first: every clause writes a constructor there, and a variable or a blank at each column before it.
/// It reads the text and the declarations alone.
fn one_deep_at_the_first_match<S: Sem>(s: &mut S, members: &[Chosen<'_, S::T>]) -> Made<S, bool> {
    for (i, m) in members.iter().enumerate() {
        let (f, st) = (m.root.f, &m.root.st);
        if !m.y.data.indices.is_empty() {
            return Ok(false);
        }
        let columns = st.delta[..m.y.position]
            .iter()
            .filter_map(|p| p.as_variable()?.place.clone());
