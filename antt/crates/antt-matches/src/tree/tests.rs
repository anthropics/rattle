// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The tree's tests, on the model: each rule by its own function, and then whole functions. Where a
//! test has the shape of one of the specification's run texts, it cites that text by the name that the
//! rule's own [RUN …] mark gives it.

use super::column::{self, Next};
use super::indirect::indirect;
use super::{Alive, at_the_root, beneath, cases, compile, every_clause_has_its_leaf, sort};
use crate::deriv::Outcome;
use crate::judge;
use crate::model::prelude::Prelude;
use crate::model::{ConId, M, Model, Span, Val, VarId};
use crate::sem::{Asked, Bound, ElimHead, Hint, Leaf, Premise, Rule, Sem, SortOf, Typed};
use crate::state::{Entry, NodeId, Parts, Role, Slot, State, Variable};
use crate::text::{
    Body, Clause, ClauseId, Form, Function, FunctionId, Named, Pat, PatPlace, PatVar, Unserved,
};
use crate::unify;
use crate::why::{Ended, HeadKind, Made, Why};
use std::rc::Rc;

const BY: Asked = Asked {
    rule: Rule::Binder,
    premise: Premise::Carrying,
};

fn ok<R>(answer: Result<R, crate::stop::Stop>) -> R {
    answer.unwrap_or_else(|_| panic!("a judgment stopped"))
}

fn made<R>(made: Made<Model, R>) -> R {
    made.unwrap_or_else(|_| panic!("expected an answer, and it was refused or stopped"))
}

fn why<R>(made: Made<Model, R>) -> Why<M> {
    match made {
        Err(Ended::Refused(failed)) => failed.into_parts().0,
        Err(Ended::Stopped(_)) => panic!("expected a refusal, and the judgment stopped"),
        Ok(_) => panic!("expected a refusal, and it was admitted"),
    }
}

// ---- the text

fn var(name: u32) -> Pat<M> {
    Pat::Variable {
        name: PatVar(name),
        at: Span(1000 + name),
    }
}

fn blank() -> Pat<M> {
    Pat::blank(Span(999))
}

/// `c p̄`, at the span `at`.
fn con(c: ConId, explicit: Vec<Pat<M>>, at: u32) -> Pat<M> {
    Pat::Con {
        cons: vec![c],
        explicit: explicit.into(),
        named: Vec::new().into(),
        at: Span(at),
    }
}

fn tuple(parts: Vec<Pat<M>>, at: u32) -> Pat<M> {
    Pat::Tuple {
        parts: parts.into(),
        labels: crate::text::Labels::places(),
        at: Span(at),
    }
}

fn clause(id: u32, explicit: Vec<Pat<M>>) -> Clause<M> {
    Clause {
        id: ClauseId(id),
        at: Span(id),
        explicit,
        named: Vec::new(),
        body: Body::Term,
        calls: Vec::new(),
    }
}

fn function(ty: Val, clauses: Vec<Clause<M>>) -> Function<M> {
    Function {
        id: FunctionId(0),
        at: Span(900),
        ty,
        binders: Vec::new(),
        explicit: clauses[0].explicit.len(),
        clauses,
    }
}

/// `(x₁ : A₁) … (xₙ : Aₙ) → ℕ`, each type made from the values of the earlier binders.
fn telescope(p: &mut Prelude, binders: Vec<(&str, &dyn Fn(&mut Prelude, &[Val]) -> Val)>) -> Val {
    let mut vars = Vec::new();
    let mut values = Vec::new();
    for (name, ty) in binders {
        let ty = ty(p, &values);
        let (x, value) = p.m.generic(name, ty);
        vars.push(x);
        values.push(value);
    }
    vars.into_iter()
        .rev()
        .fold(p.nat, |cod, x| p.m.pi_value(x, cod))
}

fn nat(p: &mut Prelude, _: &[Val]) -> Val {
    p.nat
}

fn pair_of_nats(p: &mut Prelude, _: &[Val]) -> Val {
    p.pair_ty(p.nat, p.nat)
}

/// The root's state and clauses.
fn root(p: &mut Prelude, f: &Function<M>) -> (State<M>, Vec<Alive<M>>) {
    let st = made(State::initial(&mut p.m, Form::Clauses, f));
    let alive = at_the_root(&st, f);
    (st, alive)
}

fn bound(st: &State<M>, position: usize) -> Bound<M> {
    st.delta[position].as_variable().unwrap().bound
}

/// `x ≔ value`, as a solution leaves the state (7.9): x leaves, what stands after it is bound again.
fn solve(p: &mut Prelude, st: &mut State<M>, x: VarId, value: Val) {
    let xi = st.movable_after(st.position(x).unwrap(), &[]);
    ok(st.bind_again(&mut p.m, vec![(x, value)], &[x], &xi, BY));
}

fn shown(p: &mut Prelude, st: &State<M>, slot: Slot) -> String {
    let (value, _) = ok(st.label.read(&mut p.m, slot));
    p.m.show(value)
}

fn delta(p: &Prelude, st: &State<M>) -> Vec<String> {
    st.delta
        .iter()
        .map(|e| p.m.show(e.as_variable().unwrap().bound.ty))
        .collect()
}

// ---- 4.1

#[test]
fn a_variable_occurs_once_and_a_clause_names_no_hypothesis() {
    let mut p = Prelude::new();
    let ty = telescope(&mut p, vec![("a", &nat), ("b", &nat)]);
    let suc = p.suc;
    let f = function(
        ty,
        vec![clause(0, vec![var(7), con(suc, vec![var(7)], 50)])],
    );
    let Why::NonLinear { variable, places } = why(compile(&mut p.m, &f)) else {
        panic!("another refusal")
    };
    assert!(variable == PatVar(7) && places.len() == 2);

    let named = Pat::WithHypothesis {
        field: Rc::new(var(1)),
        hypothesis: Some(PatVar(2)),
        at: Span(60),
    };
    let f = function(ty, vec![clause(0, vec![var(0), con(suc, vec![named], 50)])]);
    assert!(matches!(
        why(compile(&mut p.m, &f)),
        Why::Scope {
            named: Some(PatVar(2)),
            place: Span(60)
        }
    ));
}

// ---- 4.2: the root

#[test]
fn at_the_root_every_clause_is_alive_with_a_constraint_for_each_argument() {
    let mut p = Prelude::new();
    let ty = telescope(&mut p, vec![("a", &nat), ("b", &nat)]);
    let (zero, suc) = (p.zero, p.suc);
    let f = function(
        ty,
        vec![
            clause(0, vec![con(zero, vec![], 50), var(0)]),
            clause(1, vec![con(suc, vec![var(0)], 51), blank()]),
        ],
    );
    let (st, alive) = root(&mut p, &f);
    assert_eq!(st.label.columns, [Slot(0), Slot(1)]);
    assert!(alive.len() == 2 && alive[0].open.len() == 1 && alive[0].open[0].0 == Slot(0));
    assert_eq!(alive[0].names, [(PatVar(0), Slot(1))]);
    assert!(alive[1].names.is_empty() && alive[1].open.len() == 1);
}

// ---- 4.4

#[test]
fn two_clauses_alive_and_solved_overlap() {
    let mut p = Prelude::new();
    let ty = telescope(&mut p, vec![("a", &nat)]);
    let f = function(ty, vec![clause(0, vec![var(0)]), clause(1, vec![blank()])]);
    let (st, alive) = root(&mut p, &f);
    let both = column::first_match(&mut p.m, &f, &st, &mut alive.clone());
    let Why::Overlap { clauses, .. } = why(both) else {
        panic!("another refusal")
    };
    assert_eq!(clauses.len(), 2);
    // one alone is a leaf
    assert!(matches!(
        made(column::next(&mut p.m, &f, &st, &alive[..1])),
        Next::Leaf(one) if one.clause == ClauseId(0)
    ));
}

// ---- 4.5

/// 4.5's own example: `f zero (suc m) ; f n zero ; f (suc n) (suc m)`.
fn the_three_clauses(p: &mut Prelude, order: [usize; 3]) -> Function<M> {
    let ty = telescope(p, vec![("a", &nat), ("b", &nat)]);
    let (zero, suc) = (p.zero, p.suc);
    let clauses = [
        clause(0, vec![con(zero, vec![], 50), con(suc, vec![var(0)], 51)]),
        clause(1, vec![var(0), con(zero, vec![], 52)]),
        clause(
            2,
            vec![con(suc, vec![var(0)], 53), con(suc, vec![var(1)], 54)],
        ),
    ];
    function(ty, order.iter().map(|&k| clauses[k].clone()).collect())
}

#[test]
fn the_leftmost_column_at_which_every_clause_has_a_constructor_is_split() {
    for order in [[0, 1, 2], [2, 1, 0], [1, 0, 2]] {
        let mut p = Prelude::new();
        let f = the_three_clauses(&mut p, order);
        let (st, alive) = root(&mut p, &f);
        let Next::Split { x, .. } = made(column::next(&mut p.m, &f, &st, &alive)) else {
            panic!("no split")
        };
        // column 2, whatever the order of the clauses
        assert!(x == bound(&st, 1).var);
    }
}

#[test]
fn with_no_column_of_constructors_the_first_clause_names_the_column() {
    let mut p = Prelude::new();
    let ty = telescope(&mut p, vec![("a", &nat), ("b", &nat)]);
    let zero = p.zero;
    let f = function(
        ty,
        vec![
            clause(0, vec![var(0), con(zero, vec![], 50)]),
            clause(1, vec![var(0), var(1)]),
        ],
    );
    let (st, alive) = root(&mut p, &f);
    let Next::Split { x, .. } = made(column::next(&mut p.m, &f, &st, &alive)) else {
        panic!("no split")
    };
    assert!(x == bound(&st, 1).var);
}

/// `(n : ℕ) → HL n → Fin n → ℕ`, with `HL zero = ℕ ; HL (suc k) = ℕ × ℕ`: an eliminator stuck on n, so that `HL n` has
/// no head form.
fn get(p: &mut Prelude) -> Val {
    let hl_n = |p: &mut Prelude, v: &[Val]| {
        let (x, _) = p.m.generic("x", p.nat);
        let universe = ok(p.m.quote(p.type0));
        let head = ElimHead {
            sort: p.nat_sort,
            levels: Vec::new(),
            motive_level: 1,
            ps: Vec::new(),
            motive: p.m.lam(x, universe),
            siblings: Vec::new(),
        };
        let pair = p.pair_ty(p.nat, p.nat);
        let (at_zero, pair) = (ok(p.m.quote(p.nat)), ok(p.m.quote(pair)));
        let (k, _) = p.m.generic("k", p.nat);
        let (h, _) = p.m.generic("h", p.type0);
        let at_suc = p.m.lam(h, pair);
        let at_suc = p.m.lam(k, at_suc);
        let scrutinee = ok(p.m.quote(v[0]));
        let term =
            p.m.elim(&head, vec![at_zero, at_suc], Vec::new(), scrutinee);
        ok(p.m.eval(&term))
    };
    let fin_n = |p: &mut Prelude, v: &[Val]| p.m.data_value(p.fin, vec![], vec![v[0]]);
    telescope(p, vec![("n", &nat), ("h", &hl_n), ("i", &fin_n)])
}

#[test]
fn a_column_whose_type_has_no_head_form_is_refused_though_a_later_column_qualifies() {
    // 4.5: get (x , xs) (fz k) = x ; get (x , xs) (fs k i) = get xs i. The column is taken by the text: the leftmost
    // that qualifies is h's, and `HL n` has no head form.
    let mut p = Prelude::new();
    let ty = get(&mut p);
    let (fz, fs) = (p.fz, p.fs);
    let clause_at = |id: u32, later: Pat<M>| {
        clause(
            id,
            vec![blank(), tuple(vec![var(0), var(1)], 50 + id), later],
        )
    };
    let f = function(
        ty,
        vec![
            clause_at(0, con(fz, vec![var(2)], 60)),
            clause_at(1, con(fs, vec![var(2), var(3)], 61)),
        ],
    );
    let (st, alive) = root(&mut p, &f);
    assert!(matches!(
        why(column::next(&mut p.m, &f, &st, &alive)),
        Why::ExpectedRecord {
            x: Some(_),
            pattern: Span(50),
            head: HeadKind::Stuck,
            ..
        }
    ));
}

#[test]
fn at_a_type_with_no_head_form_a_tuple_is_told_as_no_record_and_a_constructor_as_no_data() {
    let mut p = Prelude::new();
    let ty = get(&mut p);
    let zero = p.zero;
    // a tuple there, and no other column open
    let f = function(
        ty,
        vec![clause(
            0,
            vec![blank(), tuple(vec![var(0), var(1)], 50), var(2)],
        )],
    );
    let (st, alive) = root(&mut p, &f);
    assert!(matches!(
        why(column::next(&mut p.m, &f, &st, &alive)),
        Why::ExpectedRecord {
            x: Some(_),
            pattern: Span(50),
            head: HeadKind::Stuck,
            ..
        }
    ));
    // a constructor there
    let f = function(
        ty,
        vec![clause(0, vec![blank(), con(zero, vec![], 50), var(2)])],
    );
    let (st, alive) = root(&mut p, &f);
    assert!(matches!(
        why(column::next(&mut p.m, &f, &st, &alive)),
        Why::NotData {
            x: Some(_),
            pattern: Span(50),
            head: HeadKind::Stuck,
            ..
        }
    ));
}

#[test]
fn a_column_is_opened_when_some_clause_writes_a_tuple_and_the_others_a_name() {
    let mut p = Prelude::new();
    let ty = telescope(&mut p, vec![("p", &pair_of_nats), ("b", &nat)]);
    let (zero, suc) = (p.zero, p.suc);
    let f = function(
        ty,
        vec![
            clause(0, vec![var(0), con(zero, vec![], 50)]),
            clause(
                1,
                vec![tuple(vec![var(0), var(1)], 51), con(suc, vec![var(2)], 52)],
            ),
        ],
    );
    let (st, alive) = root(&mut p, &f);
    let Next::Open { x, at } = made(column::next(&mut p.m, &f, &st, &alive)) else {
        panic!("no opening")
    };
    assert!(x == bound(&st, 0).var && at == Span(51));
}

// ---- 4.6, 18.7

#[test]
fn a_pattern_is_held_to_the_declaration_before_the_split_is_made() {
    let mut p = Prelude::new();
    let ty = telescope(&mut p, vec![("a", &nat)]);
    let (suc, tt) = (p.suc, p.tt);
    let refusal = |p: &mut Prelude, pat: Pat<M>| {
        let f = function(ty, vec![clause(0, vec![pat])]);
        let (st, alive) = root(p, &f);
        why(column::next(&mut p.m, &f, &st, &alive))
    };
    assert!(matches!(
        refusal(&mut p, con(tt, vec![], 50)),
        Why::WrongConstructor {
            place: Span(50),
            ..
        }
    ));
    // q2 (suc a b) = a: two arguments, where `suc` has one field
    assert!(matches!(
        refusal(&mut p, con(suc, vec![var(0), var(1)], 50)),
        Why::ConstructorArity {
            found: 2,
            fields: 1,
            ..
        }
    ));
    let named = Pat::Con {
        cons: vec![suc],
        explicit: vec![var(0)].into(),
        named: vec![Named {
            positions: vec![None],
            name_at: Span(60),
            after: 0,
            passed_over: false,
            pat: var(1),
        }]
        .into(),
        at: Span(50),
    };
    assert!(matches!(
        refusal(&mut p, named),
        Why::NoSuchField { name: Span(60), .. }
    ));
    // an overloaded name is resolved by the type
    let either = Pat::Con {
        cons: vec![tt, suc],
        explicit: vec![var(0)].into(),
        named: Vec::new().into(),
        at: Span(50),
    };
    let f = function(ty, vec![clause(0, vec![either])]);
    let (st, alive) = root(&mut p, &f);
    assert!(matches!(
        made(column::next(&mut p.m, &f, &st, &alive)),
        Next::Split { .. }
    ));
}

#[test]
fn a_clause_goes_to_the_case_of_its_constructor_and_to_no_other() {
    let mut p = Prelude::new();
    let f = the_three_clauses(&mut p, [0, 1, 2]);
    let (mut st, alive) = root(&mut p, &f);
    // the case `suc` of the split of column 2
    let declared = ok(p.m.declared(p.nat_sort, Span(0)));
    let decl = declared.con(p.suc).unwrap().1;
    let field = Bound::fresh(&mut p.m, p.nat, Hint::Field(p.suc, 0));
    let here = made(sort(
        &mut p.m,
        &mut st,
        Slot(1),
        decl,
        &[field],
        &[],
        &alive,
    ));
    assert_eq!(here.iter().map(|a| a.clause.0).collect::<Vec<_>>(), [0, 2]);
    // the field has a new slot, direct, listed as the part of x's
    let Parts::Con(c, parts) = &st.label.row(Slot(1)).parts else {
        panic!("no parts")
    };
    let [of_the_field] = parts[..] else {
        panic!("suc has one field, so x's slot has one part")
    };
    assert!(*c == p.suc);
    assert!(st.label.row(of_the_field).own == Some(field.var));
    // clause 0's `suc m` is replaced by `z /? m`, which is solved
    assert_eq!(here[0].names, [(PatVar(0), of_the_field)]);
    assert!(here[0].open.len() == 1 && here[0].open[0].0 == Slot(0));
    // the order of columns: by the argument, then depth first
    assert_eq!(st.label.in_order(), [Slot(0), Slot(1), of_the_field]);
}

#[test]
fn two_constraints_on_one_slot_must_name_one_constructor() {
    let mut p = Prelude::new();
    let ty = telescope(&mut p, vec![("a", &nat)]);
    let (zero, suc) = (p.zero, p.suc);
    let f = function(ty, vec![clause(0, vec![con(suc, vec![var(0)], 50)])]);
    let (st, mut alive) = root(&mut p, &f);
    let declared = ok(p.m.declared(p.nat_sort, Span(0)));
    let held = |p: &mut Prelude, alive: &[Alive<M>]| {
        let (family, ty) = (p.nat_sort, p.nat);
        cases::held_to_the_declaration(&mut p.m, &f, &st, Slot(0), family, ty, &declared, alive)
    };
    let sent = PatPlace::column(0);
    (alive[0].open).push((Slot(0), con(suc, vec![blank()], 51), sent.clone()));
    assert!(held(&mut p, &alive).is_ok());
    alive[0].open.push((Slot(0), con(zero, vec![], 52), sent));
    let Err(failed) = held(&mut p, &alive) else {
        panic!("admitted")
    };
    assert!(matches!(failed.into_parts().0, Why::Unreachable { .. }));
}

// ---- 4.7

/// `(m n : ℕ) → ℕ` with one clause `f _ pat` for each of `pats`, and then `n ≔ value(m)`: n's slot is indirect.
fn at_a_solved_slot(
    p: &mut Prelude,
    pats: Vec<Pat<M>>,
    value: impl Fn(&mut Prelude, Val) -> Val,
) -> (Function<M>, State<M>, Vec<Alive<M>>) {
    let ty = telescope(p, vec![("m", &nat), ("n", &nat)]);
    let clauses = pats.into_iter().enumerate();
    let f = function(
        ty,
        clauses
            .map(|(k, pat)| clause(k as u32, vec![blank(), pat]))
            .collect(),
    );
    let (mut st, alive) = root(p, &f);
    let (m, n) = (bound(&st, 0), bound(&st, 1));
    let value = value(p, m.value);
    solve(p, &mut st, n.var, value);
    assert!(st.label.row(Slot(1)).own.is_none());
    (f, st, alive)
}

#[test]
fn rows_3_and_5_a_constructor_goes_on_to_the_fields_and_a_variable_to_its_own_slot() {
    let mut p = Prelude::new();
    let suc = p.suc;
    let pat = con(suc, vec![con(suc, vec![var(0)], 51)], 50);
    let (f, mut st, mut alive) = at_a_solved_slot(&mut p, vec![pat], |p, m| p.suc_value(m));
    assert!(made(indirect(&mut p.m, &f, &mut st, &mut alive)).is_none());
    // row 3 made a new, indirect slot that holds m; row 5 sent `suc k` on to m's own slot
    let Parts::Con(c, parts) = &st.label.row(Slot(1)).parts else {
        panic!("row 3 gives the slot its constructor's parts")
    };
    let [of_the_field] = parts[..] else {
        panic!("suc has one field")
    };
    assert!(*c == suc);
    assert!(st.label.row(of_the_field).own.is_none() && shown(&mut p, &st, of_the_field) == "m");
    assert!(alive[0].open.len() == 1 && alive[0].open[0].0 == Slot(0));
    assert!(alive[0].open[0].1.at() == Span(51));
    // and column 1 is then split
    let m = bound(&st, 0).var;
    assert!(matches!(
        made(column::next(&mut p.m, &f, &st, &alive)),
        Next::Split { x, at: Span(51) } if x == m
    ));
}

#[test]
fn row_4_another_constructor_drops_the_clause_which_then_reaches_no_leaf() {
    let mut p = Prelude::new();
    let zero = p.zero;
    let pat = con(zero, vec![], 50);
    let (f, mut st, mut alive) = at_a_solved_slot(&mut p, vec![pat], |p, m| p.suc_value(m));
    let Why::Unreachable {
        clause, dropped_by, ..
    } = why(indirect(&mut p.m, &f, &mut st, &mut alive))
    else {
        panic!("another refusal")
    };
    assert!(clause.id == ClauseId(0) && dropped_by.len() == 1);
    assert_eq!(p.m.show(dropped_by[0].value), "(suc m)");
}

#[test]
fn at_row_4_a_constructor_of_another_type_is_told_as_at_a_split() {
    let mut p = Prelude::new();
    let pat = con(p.tt, vec![], 50);
    let (f, mut st, mut alive) = at_a_solved_slot(&mut p, vec![pat], |p, m| p.suc_value(m));
    assert!(matches!(
        why(indirect(&mut p.m, &f, &mut st, &mut alive)),
        Why::WrongConstructor {
            place: Span(50),
            ..
        }
    ));
}

#[test]
fn row_7_anything_else_is_inaccessible_and_an_instance_may_admit_it() {
    let mut p = Prelude::new();
    let endo = p.m.arrow(p.nat, p.nat);
    let (g, g_value) = p.m.outer("g", endo);
    let suc = p.suc;
    let pat = || con(suc, vec![var(0)], 50);
    let stuck = move |p: &mut Prelude, m| ok(p.m.apply(g_value, m));
    let (f, mut st, mut alive) = at_a_solved_slot(&mut p, vec![pat()], stuck);
    assert!(matches!(
        why(indirect(&mut p.m, &f, &mut st, &mut alive)),
        Why::Inaccessible {
            pattern: Span(50),
            ..
        }
    ));
    // at g := λ x. x the value IS m: row 5. The converse of Law 2 is not claimed (1.3).
    let (x, x_value) = p.m.generic("x", p.nat);
    let id = p.m.lam_value(x, x_value);
    let at_sigma = move |p: &mut Prelude, m| {
        let gm = ok(p.m.apply(g_value, m));
        ok(p.m.instance(gm, &[(g, id)]))
    };
    let (f, mut st, mut alive) = at_a_solved_slot(&mut p, vec![pat()], at_sigma);
    assert!(made(indirect(&mut p.m, &f, &mut st, &mut alive)).is_none());
    assert!(alive[0].open[0].0 == Slot(0));
}

/// `(z p : ℕ × ℕ) → ℕ`, one clause `f _ pat`, and then `p ≔ value(z)`.
fn at_a_solved_pair(
    p: &mut Prelude,
    pat: Pat<M>,
    value: impl Fn(&mut Prelude, Val) -> Val,
) -> (Function<M>, State<M>, Vec<Alive<M>>) {
    let ty = telescope(p, vec![("z", &pair_of_nats), ("p", &pair_of_nats)]);
    let f = function(ty, vec![clause(0, vec![blank(), pat])]);
    let (mut st, alive) = root(p, &f);
    let (z, pair) = (bound(&st, 0), bound(&st, 1));
    let value = value(p, z.value);
    solve(p, &mut st, pair.var, value);
    (f, st, alive)
}

#[test]
fn row_1_a_tuple_reads_projections_and_opens_nothing_also_at_a_live_variable() {
    // 4.7's run text L2-law: the base's value is `h z`, no variable; at h := λ x. x it IS z. Row 1
    // asks no head form of the value, so base and instance do the same.
    let mut p = Prelude::new();
    let pair = p.pair_ty(p.nat, p.nat);
    let endo = p.m.arrow(pair, pair);
    let (h, h_value) = p.m.outer("h", endo);
    let (x, x_value) = p.m.generic("x", pair);
    let id = p.m.lam_value(x, x_value);
    let pat = || tuple(vec![var(0), var(1)], 50);
    let base = move |p: &mut Prelude, z| ok(p.m.apply(h_value, z));
    let instance = move |p: &mut Prelude, z| {
        let hz = ok(p.m.apply(h_value, z));
        ok(p.m.instance(hz, &[(h, id)]))
    };
    let mut seen = Vec::new();
    for value in [&base as &dyn Fn(&mut Prelude, Val) -> Val, &instance] {
        let (f, mut st, mut alive) = at_a_solved_pair(&mut p, pat(), value);
        assert!(made(indirect(&mut p.m, &f, &mut st, &mut alive)).is_none());
        assert!(alive[0].open.is_empty());
        let Parts::Tuple(parts, _) = &st.label.row(Slot(1)).parts else {
            panic!("row 1 gives the slot a tuple's parts")
        };
        let [first, second] = parts[..] else {
            panic!("the pair has two parts")
        };
        assert_eq!(alive[0].names, [(PatVar(0), first), (PatVar(1), second)]);
        assert!(st.label.row(first).own.is_none() && st.label.row(second).own.is_none());
        // z is still whole
        assert_eq!(st.delta.len(), 1);
        seen.push((shown(&mut p, &st, first), shown(&mut p, &st, second)));
    }
    assert_eq!(seen[0], ("(h z).0".to_owned(), "(h z).1".to_owned()));
    assert_eq!(seen[1], ("z.0".to_owned(), "z.1".to_owned()));
}

#[test]
fn row_2_a_tuple_at_no_record_type_or_of_another_arity_is_refused() {
    let mut p = Prelude::new();
    let pat = tuple(vec![var(0), var(1)], 50);
    let (f, mut st, mut alive) = at_a_solved_slot(&mut p, vec![pat], |p, m| p.suc_value(m));
    assert!(matches!(
        why(indirect(&mut p.m, &f, &mut st, &mut alive)),
        Why::ExpectedRecord {
            x: None,
            pattern: Span(50),
            head: HeadKind::Data,
            ..
        }
    ));
    let pat = tuple(vec![var(0), var(1), var(2)], 50);
    let (f, mut st, mut alive) = at_a_solved_pair(&mut p, pat, |_, z| z);
    assert!(matches!(
        why(indirect(&mut p.m, &f, &mut st, &mut alive)),
        Why::TupleArity {
            x: None,
            found: 3,
            wanted: 2,
            ..
        }
    ));
}

#[test]
fn row_6_a_constructor_at_a_component_asks_for_the_opening() {
    // (z : ℕ × ℕ) (n : ℕ), n ≔ z.0, and `suc k` at n's slot
    let mut p = Prelude::new();
    let ty = telescope(&mut p, vec![("z", &pair_of_nats), ("n", &nat)]);
    let suc = p.suc;
    let f = function(
        ty,
        vec![clause(0, vec![blank(), con(suc, vec![var(0)], 50)])],
    );
    let (mut st, mut alive) = root(&mut p, &f);
    let (z, n) = (bound(&st, 0), bound(&st, 1));
    let first = p.m.field(p.pair, 0);
    let z0 = ok(p.m.project(z.value, first));
    solve(&mut p, &mut st, n.var, z0);
    assert!(made(indirect(&mut p.m, &f, &mut st, &mut alive)) == Some((z.var, Span(50))));

    // the opening; then the constraint goes to the component's slot, which is direct
    let from = st.copy_from(z.var, None, &[]);
    let stays = ok(judge::what_stays(&mut p.m, &st, z.var, BY, &from))
        .unwrap_or_else(|_| panic!("what stays does not live before z"));
    made(unify::open(
        &mut p.m,
        &mut st,
        z.var,
        stays,
        true,
        BY,
        Span(50),
    ));
    assert_eq!(delta(&p, &st), ["ℕ", "ℕ"]);
    assert!(made(indirect(&mut p.m, &f, &mut st, &mut alive)).is_none());
    let Parts::Tuple(parts, _) = &st.label.row(Slot(0)).parts else {
        panic!("no parts")
    };
    assert!(alive[0].open[0].0 == parts[0]);
    assert!(st.label.row(parts[0]).own == Some(bound(&st, 0).var));
}

/// 4.7's run text L/O3: a variable with no slot of its own, which two slots hold. `(m n : ℕ) → ℕ`, y put in
/// front as a `rec` node's index variable is, `m ≔ y`, `n ≔ y`.
