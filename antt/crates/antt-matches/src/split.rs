// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The rule for a split (section 5).
//!
//! One rule serves every split of a function's tree, indexed or not (10.1), an absurd split (4.8) and an
//! `ind` node (11.6) among them. [`split`] asks 5.1's premises and makes the node's record; [`case`] makes
//! each case's state (5.2) and has its equations taken; [`begin`] is the part of 5.2 that 11.7's state
//! shares. The terms are [`crate::lower`]'s.
//!
//! What sections 14 and 15 add is decided in [`crate::faces`], and called from here: 14.4 (a) among the
//! premises; a path constructor's cube (14.2); the face check (14.5) of that cube, of every cube that the
//! split has bound again, and of every cube that a step's Ξ has.

use std::rc::Rc;

use crate::deriv::{
    CaseStart, DataHead, Frame, NodeAt, Outcome, Split, SplitForm, SplitParts, Taken,
};
use crate::faces;
use crate::judge::{self, Formed};
use crate::lower::{self, carry};
use crate::rec::at_or_beneath;
use crate::rec::descent::{Written, field_of_a_pattern};
use crate::sem::{
    Ask, Asked, At, Bound, Con, Copied, Declared, Dom, ElimHead, FaceKind, Hint, Lv, Premise, Rule,
    SegEntry, Sem, SortOf, Tm, Typed, Types, V, Var,
};
use crate::state::{
    CaseInHand, Cube, Entry, Equation, EquationAt, Face, FieldNow, InAStep, Label, NodeKind,
    NodeRecord, Part, Parts, Present, Recursion, Role, Slot, Standing, State, TargetPlace,
    Variable,
};

use crate::text::{Function, Pat, PatPlace, PatStep, PatVar, Pool, Unserved};
use crate::tree::{self, Alive};
use crate::unify;
use crate::why::{Ended, HeadKind, Invariant, Made, Why};

const EMISSION: Asked = Asked {
    rule: Rule::Lowering,
    premise: Premise::Emission,
};

/// The split of x (5.1): plain, absurd (4.8: `alive` is empty) or `ind` (11.6: `node` is there). It asks
/// 5.1's premises in their order, records the node (3.5), makes the [`Split`] and its motive
/// ([`crate::lower::motive`]), compiles the cases in the declaration's order by [`case`], each with the
/// earlier methods in hand (9.4), and emits by [`crate::lower::split`].
///
/// `at` is the span of the pattern that asked for the split; at an absurd split, of the clause. At an
/// `ind` node 11.5's premises have been asked by [`crate::rec::place`], and `node` holds their yeses; at any
/// other split 15.2's premise is asked here, of x.
pub fn split<S: Sem>(
    s: &mut S,
    f: &Function<S::T>,
    mut st: State<S::T>,
    x: Var<S>,
    at: At<S>,
    node: Option<NodeAt<S::T>>,
    alive: Vec<Alive<S::T>>,
    mut unserved: Unserved,
) -> Made<S, Tm<S>> {
    let rule = match &node {
        Some(_) => Rule::Ind,
        None if alive.is_empty() => Rule::AbsurdSplit,
        None => Rule::Split,
    };
    let at_the_root = st.root_bound_from.take();
    let in_a_step = st.step_names.take();
    let alone = node.is_none() && in_a_step.is_none() && unserved.pools.is_empty();
    let (mut split, declared) = premises(s, &mut st, x, at, node, rule)?;
    if alone && !declared.path_constructors {
        let kept = kept_at(&st, &split);
        split = split.keeping(kept);
    }
    let head = st.asked(lower::motive(s, &split), s, EMISSION, &[], at)?;
    if declared.path_constructors {
        // 11.3, "Beneath a split at a higher inductive type": what is left in all the cases together.
        unserved.pools.push(Pool {
            node: split.parts().node.0,
            calls: unserved.own.clone(),
        });
    }

    let mut methods = Vec::with_capacity(declared.cons.len());
    #[cfg(antt_second_reading)]
    crate::flip::last_case_first(
        s,
        (f, &st),
        (&split, &head, &declared),
        (rule, at),
        (&alive, &unserved),
        &mut methods,
    )?;
    for con in methods.len()..declared.cons.len() {
        let here = Case {
            split: &split,
            head: &head,
            declared: &declared,
            con,
            earlier: &methods,
            rule,
            at,
        };
        let in_the_case = st.copied(s);
        match case(s, f, in_the_case, here, &alive, &unserved) {
            // Only to word the refusal, in the second run of a refused declaration (18.2): a case that is refused as missing (4.8)
            // has refused the match, and its refusal is what this split gives back. First the cases after it are gone
            // through, so that the refusal can list every clause that is wanted.
            Err(Ended::Refused(failed))
                if failed.is_a_missing_case() && !declared.path_constructors && s.seeking() =>
            {
                let so_far = Case {
                    split: &split,
                    head: &head,
                    declared: &declared,
                    con,
                    earlier: &methods,
                    rule,
                    at,
                };
                s.apart(|s| {
                    s.reading_no_body(|s| {
                        s.scope(|s| the_later_cases(s, f, &st, so_far, &alive, &unserved));
                    });
                });
                return Err(failed.into());
            }
            method => methods.push(method?),
        }
    }
    let from = lower::bound_beneath_the_eliminator(&split, &st.delta);
    let term = match (from, at_the_root, in_a_step) {
        (Some(from), Some(bound_from), _) => {
            bound_from.set(from);
            lower::split_at_the_root(s, &split, &head, methods, &st.delta[from..])
        }
        (Some(_), None, Some(InAStep::Above(y, named))) if y == x => {
            lower::split_in_a_step(s, &split, head, methods, &named)
        }
        (_, None, Some(InAStep::AdmittedOnce))
            if let Some(outside) = not_bound_again(&split, &st.delta) =>
        {
            let named = lower::named_at_the_root(s, &split, &head, &[]);
            let (e, ty, applied) = st.asked(named, s, EMISSION, &[], at)?;
            let itself = s.var(e);
            let eliminator = s.let_eliminator(e, ty.clone(), &head, methods, itself);
            let once = admitted_once(s, &st.label, &outside, eliminator, ty.clone(), at)?;
            let once = at_its_binders(s, once, &outside);
            Ok(s.let_in(e, ty, once, applied))
        }
        _ => lower::split(s, &split, &head, methods),
    };
    Ok(st.asked(term, s, EMISSION, &[], at)?)
}

/// K of 5.4. For each record in one of whose fields x lies: its other fields in Δ₂ whose types can name neither x nor what is bound again. It reads declarations, places and positions.
fn kept_at<T: Types>(st: &State<T>, split: &Split<T>) -> Vec<T::Var> {
    let p = split.parts();
    let mut kept = Vec::new();
    let place = st.variable(p.x.var).and_then(|x| x.place.as_ref());
    let Some(place) = place.filter(|_| p.frame.xi.iter().all(|e| e.as_cube().is_none())) else {
        return kept;
    };
    let at_x = st.position(p.x.var).expect("x is live");
    for node in &st.nodes {
        let NodeKind::Opening(Some(fields)) = &node.kind else {
            continue;
        };
        let (Parts::Tuple(slots, _), Some(PatStep::Tuple(j, _))) = (
            &st.label.row(fields.slot).parts,
            (place.path.get(fields.place.path.len()))
                .filter(|_| at_or_beneath(place, &fields.place)),
        ) else {
            continue;
        };
        // (The parameters name what stood before the record. If all of that stands as it stood, nothing has been put for it. No cube is bound again here.)
        let before = node.telescope.iter().filter(|it| it.part == Part::Before);
        let before_x = |y| st.delta[..at_x].iter().any(|e| e.binds(y));
        let parameters_stand = { before }.all(|it| it.cube.is_some() || before_x(it.was));
        // by field: its variable, if its type names nothing that is bound again
        let mut clear: Vec<Option<T::Var>> = Vec::with_capacity(slots.len());
        for (k, rests) in fields.rest_on.iter().enumerate() {
            let row = st.label.row(slots[k]);
            let whole = row.own.filter(|_| matches!(row.parts, Parts::Whole));
            let whole = whole.filter(|y| k != *j && st.position(*y).is_some());
            clear.push(whole.filter(|y| {
                before_x(*y)
                    || ((parameters_stand || !rests.on_parameters)
                        && rests.on_fields.iter().all(|d| clear[*d].is_some()))
            }));
        }
        kept.extend(clear.into_iter().flatten().filter(|y| !before_x(*y)));
    }
    kept
}

/// The entries of `delta` that the node does not bind again, if each is a variable.
pub(crate) fn not_bound_again<T: Types>(
    split: &Split<T>,
    delta: &[Entry<T>],
) -> Option<Vec<SegEntry<T>>> {
    let p = split.parts();
    let again = |e: &Entry<T>| {
        e.binds(p.x.var) || (p.reach.iter().chain(&p.frame.xi)).any(|x| x.key() == e.key())
    };
    (delta.iter().filter(|e| !again(e)))
        .map(|e| Some(SegEntry::Variable(e.as_variable()?.bound)))
        .collect()
}

/// For a refusal's words alone ([`split`]): `failed` is a case that was refused as missing, with the methods before it. The cases
/// after it are compiled, and what is missing in them tells itself from inside ([`Sem::is_missing`]); nothing else comes of
/// them, and nothing comes out. It runs apart ([`Sem::apart`]), in a scope of its own, and no clause's body is read in it
/// ([`Sem::reading_no_body`]).
///
/// A method's type is read at its place among the methods (9.4, [`Sem::method_type`]), so for each case that gave no method a
/// variable of that method's type stands in. No later type looks into it: the data type has no path constructor.
fn the_later_cases<S: Sem>(
    s: &mut S,
    f: &Function<S::T>,
    st: &State<S::T>,
    failed: Case<'_, S::T>,
    alive: &[Alive<S::T>],
    unserved: &Unserved,
) {
    // (it goes down into the cases, which can come here again)
    s.probe_stack();
    // (every missing case beneath reads the whole label, so it is brought up to date once, here)
    let mut st = st.clone();
    for slot in st.label.in_order() {
        if st.label.brought_up(s, slot).is_err() {
            return;
        }
    }
    let mut methods = failed.earlier.to_vec();
    let mut wanting = true;
    for con in failed.con..failed.declared.cons.len() {
        if !wanting {
            let here = Case {
                con,
                earlier: &methods,
                ..failed
            };
            match case(s, f, st.clone(), here, alive, unserved) {
                Ok(method) => methods.push(method),
                Err(Ended::Refused(_)) => wanting = true,
                Err(Ended::Stopped(_)) => return,
            }
        }
        if std::mem::take(&mut wanting) {
            let c = failed.declared.cons[con].con;
            let Ok(ty) = s.method_type(c, failed.head, &methods) else {
                return;
            };
            let stands_in = Bound::fresh(s, ty, Hint::Nothing);
            methods.push(s.var(stands_in.var));
        }
    }
}

/// `λ over. term`, at `Π over. ty`, handed over to be admitted once ([`Sem::shared`]): what comes back is what is named
/// wherever the term is wanted. `term` and `ty` name nothing that this crate has bound but `over`.
pub(crate) fn admitted_once<S: Sem>(
    s: &mut S,
    label: &Label<S::T>,
    over: &[SegEntry<S::T>],
    term: Tm<S>,
    mut ty: Tm<S>,
    at: At<S>,
) -> Made<S, Tm<S>> {
    for entry in over.iter().rev() {
        ty = match entry {
            SegEntry::Variable(x) => {
                label.asked(lower::pi_all(s, &[*x], ty), s, EMISSION, &[], at)?
            }
            SegEntry::Cube(dims) => dims.iter().rev().fold(ty, |ty, i| s.pi_dim(i.0, ty)),
        };
    }
    let closed = lower::lam_all(s, binders_of(over).into_iter(), term);
    let reference = s.shared(closed, ty);
    Ok(label.asked(reference, s, EMISSION, &[], at)?)
}

/// `P ȳ y'`, as a term with no β-redex: a motive may be a λ, which the kernel checks and does not infer, so it cannot
/// stand at the head of an application. It is evaluated, applied, and read back.
pub(crate) fn motive_at<S: Sem>(s: &mut S, motive: &Tm<S>, binders: &[Bound<S::T>]) -> Ask<Tm<S>> {
    let mut at_them = s.eval(motive)?;
    for x in binders {
        at_them = s.apply(at_them, x.value)?;
    }
    s.quote_type(at_them)
}

/// What [`admitted_once`] gave, under `over`'s own binders.
pub(crate) fn at_its_binders<S: Sem>(
    s: &mut S,
    reference: Tm<S>,
    over: &[SegEntry<S::T>],
) -> Tm<S> {
    let binders = binders_of(over).into_iter().map(|x| s.var(x)).collect();
    lower::apply(s, reference, binders)
}

/// The binders of `entries`, one for each dimension of a cube.
pub(crate) fn binders_of<T: Types>(entries: &[SegEntry<T>]) -> Vec<T::Var> {
    (entries.iter())
        .flat_map(|entry| match entry {
            SegEntry::Variable(x) => vec![x.var],
            SegEntry::Cube(dims) => dims.iter().map(|i| i.0).collect(),
        })
        .collect()
}

/// `head`'s motive, admitted once at `Π ȳ (x' : X ps ȳ). Type κ`; under `over`'s binders.
pub(crate) fn motive_admitted_once<S: Sem>(
    s: &mut S,
    label: &Label<S::T>,
    split: &Split<S::T>,
    head: &ElimHead<S::T>,
    over: &[SegEntry<S::T>],
    at: At<S>,
) -> Made<S, Tm<S>> {
    let ty = s.scope(|s| {
        let (ys, scrutinee) = lower::indices_and_scrutinee(s, split)?;
        let binders: Vec<Bound<S::T>> = ys.into_iter().chain([scrutinee]).collect();
        let universe = s.universe(head.motive_level);
        lower::pi_all(s, &binders, universe)
    });
    let ty = label.asked(ty, s, EMISSION, &[], at)?;
    let motive = admitted_once(s, label, over, head.motive.clone(), ty, at)?;
    Ok(at_its_binders(s, motive, over))
}

/// 5.1's premises on the state, in their order, and the node's record (3.5). `st` is the state at the
/// node; it comes back with the node recorded, and with the type of each entry that stays as its witness
/// (15.2). x is still in it.
pub fn premises<S: Sem>(
    s: &mut S,
    st: &mut State<S::T>,
    x: Var<S>,
    at: At<S>,
    node: Option<NodeAt<S::T>>,
    rule: Rule,
) -> Made<S, (Split<S::T>, Rc<Declared<S::T>>)> {
    let position = st.position(x).expect("4.5 and 4.8 name a live variable");
    let variable = st
        .variable(x)
        .expect("x is a variable, no dimension")
        .clone();
    let bound = variable.bound;

    // T has head form X {ℓ̄} ps ē. A data type is a Kan type, and x's entry has its level.
    let by = Asked::new(rule, Premise::TypeHead);
    let not_data = |s: &mut S, st: &State<S::T>, head| {
        let why = Why::NotData {
            x: Some(st.tell(&st.delta[position])),
            scrutinee: bound.typed(),
            pattern: at,
            head,
        };
        st.refused(s, why, at)
    };
    let (head, _) = st.formed(s, bound.ty, by, at, |s| not_data(s, st, HeadKind::Stuck))?;
    let kind = HeadKind::from(&head);
    let (
        Formed::Data {
            sort,
            levels,
            ps,
            indices,
        },
        SortOf::Kan(level),
    ) = (head, variable.sort)
    else {
        return Err(not_data(s, st, kind).into());
    };

    // G is a Kan type.
    let by = Asked::new(rule, Premise::GoalSort);
    let goal = Typed {
        value: st.goal,
        ty: st.goal,
    };
    let SortOf::Kan(goal_level) = st.asked(s.sort(st.goal), s, by, &[goal], at)? else {
        let why = Why::GoalIsAPretype {
            goal: st.goal,
            node: by,
        };
        return Err(st.refused(s, why, at).into());
    };

    // Every face of every cube of Δ₁ is a neighbor's (14.4 (a)).
    faces::inside_a_cube(s, st, x, at)?;

    // The type of every variable of Δ₂ that stays lives before x; before e₀ at a node with a reach.
    let (form, reach, serves, stays, parameters, block, pinned) = match node {
        Some(node) => (
            SplitForm::Ind,
            node.reach,
            node.serves,
            node.stays,
            node.parameters,
            node.block,
            node.pinned,
        ),
        None => {
            let by = Asked::new(rule, Premise::Stays);
            let from = st.copy_from(x, None, &[]);
            let stays = judge::what_stays(s, st, x, by, &from);
            match st.asked(stays, s, by, &[], at)? {
                Ok(stays) => (
                    SplitForm::Plain,
                    Vec::new(),
                    Vec::new(),
                    stays,
                    Vec::new(),
                    None,
                    Vec::new(),
                ),
                Err((entry, no)) => {
                    let why = Why::StaysOver {
                        entry: st.told_of(entry.var),
                        not_before: Box::new(no.told(st)),
                    };
                    return Err(st.refused(s, why, at).into());
                }
            }
        }
    };
    // What stays keeps its binder, and x and Δ₂'s old binders leave: its type is put in the state as its
    // witness (15.2; 17.3, 3). The search for the witness is run even where the type
    // already names nothing that leaves (17.2).
    unify::put_the_witnesses_of_what_stays(s, st, at, &stays, rule)?;

    // What the lowering wants and may not ask: the declaration's facts, and each index type's level.
    let by = Asked::new(rule, Premise::Declared);
    let declared = st.asked(s.declared(sort, at), s, by, &[bound.typed()], at)?;
    let mut index_levels = Vec::with_capacity(indices.len());
    for e in &indices {
        let by = Asked::new(rule, Premise::EntrySort);
        match st.asked(s.sort(e.ty), s, by, &[*e], at)? {
            SortOf::Kan(level) => index_levels.push(level),
            // `Id` is formed at no pretype (15.5 (b)), and no declaration has an index at one.
            SortOf::Pretype => return Err(st.broken(s, Invariant::Telescope, at).into()),
        }
    }

    // The node's record (3.5): its telescope and the label as they stand, before anything changes.
    let xi = st.movable_after(position, &[]);
    let kind = match (form, variable.place) {
        (SplitForm::Ind, Some(place)) => NodeKind::Ind(Recursion {
            sort,
            place,
            serves,
            indices: indices.clone(),
            goal: st.goal,
            block,
            pinned,
            solved: st.solved_places(),
        }),
        // A node on a variable at no place serves no call (11.3, 1), so nothing reads its record.
        (SplitForm::Ind, None) | (SplitForm::Plain, _) => NodeKind::Split,
    };
    let telescope = telescope(st, position, &reach);
    let record = NodeRecord {
        kind,
        at,
        telescope,
        columns: st.columns_now(),
    };
    s.holds(record.weight());
    let node = st.record_node(record);

    let parts = SplitParts {
        node,
        form,
        x: bound,
        data: DataHead {
            sort,
            levels,
            ps,
            level,
        },
        indices,
        index_levels,
        rests_on: declared.rests_on.clone(),
        taken: Default::default(),
        kept: Vec::new(),
        reach: st.entries(&reach),
        frame: Frame {
            xi: st.entries(&xi),
            goal: st.goal,
            goal_level,
        },
    };
    Ok((Split::new(stays, parameters, parts), declared))
}

/// A node's telescope as its record has it (3.5): a row for every entry of Δ, in Δ's order, as it stands at
/// the node. `in_hand` is the position of x, or y; `reach` is Σ, by its keys.
pub fn telescope<T: Types>(st: &State<T>, in_hand: usize, reach: &[T::Var]) -> Vec<Present<T>> {
    let part = |i: usize| {
        let entry = &st.delta[i];
        if reach.contains(&entry.key()) {
            Part::Reach
        } else if i < in_hand {
            Part::Before
        } else if i == in_hand {
            Part::InHand
        } else if st.standing(i) == Standing::Stays {
            Part::Stays
        } else if brought_in(entry) {
            Part::BroughtIn
        } else {
            Part::After
        }
    };
    (0..st.delta.len())
        .flat_map(|i| present(&st.label, &st.delta[i], part(i)))
        .collect()
}

/// Whether an entry is of Δᵍ (15.4).
pub(crate) fn brought_in<T: Types>(entry: &Entry<T>) -> bool {
    entry.brought_in().is_some()
}

/// An entry as a node's record has it (3.5): a row for a variable, one for each dimension of a cube.
/// `label` is that of the state in which the entry stands as it is.
pub fn present<T: Types>(label: &Label<T>, entry: &Entry<T>, part: Part) -> Vec<Present<T>> {
    match entry {
        Entry::Variable(v) => vec![Present {
            was: v.bound.var,
            was_ty: Some(v.bound.ty),
            part,
            place: v.place.clone(),
            held: label.held_from_now(v.bound.value, Some(v.bound.ty)),
            cube: None,
        }],
        Entry::Cube(c) => (c.dims.iter().zip(&c.places))
            .map(|(dim, place)| Present {
                was: dim.0,
                was_ty: None,
                part,
                place: place.clone(),
                held: label.held_from_now(dim.1, None),
                cube: Some(c.dims[0].0),
            })
            .collect(),
    }
}

/// Which case of which split.
pub struct Case<'a, T: Types> {
    /// The split.
    pub split: &'a Split<T>,
    /// Its motive, with the sort, the levels and ps.
    pub head: &'a ElimHead<T>,
    /// X's declaration.
    pub declared: &'a Rc<Declared<T>>,
    /// c's position in it.
    pub con: usize,
    /// The methods already emitted: those of the earlier constructors (9.4).
    pub earlier: &'a [T::Tm],
    /// The rule under which the split's premises were asked: the case's questions are told under the same (19.7).
    pub rule: Rule,
    /// The split's span.
    pub at: T::At,
}

/// The case of a constructor (5.2). Inside one scope it binds the fields and the hypotheses, makes the
/// case's state ([`begin`]) and its [`CaseStart`], sorts the clauses and makes the fields' slots (4.6:
/// **before the equations are taken**, so that the slots' values are carried through the steps), has the
/// equations taken ([`crate::unify::equations`]), has the subtree built or the case held to 4.8 and 4.9
/// ([`crate::tree::beneath`]), wraps the steps ([`crate::faces::steps`]) and binds the method
/// ([`crate::lower::method`]). `st` is the state at the split, x still in it. It gives back the method.
pub fn case<S: Sem>(
    s: &mut S,
    f: &Function<S::T>,
    st: State<S::T>,
    case: Case<'_, S::T>,
    alive: &[Alive<S::T>],
    unserved: &Unserved,
