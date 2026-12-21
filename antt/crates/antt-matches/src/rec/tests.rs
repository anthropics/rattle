// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Section 11 on the model: the two worked examples (N2l, E4l), the texts of 11.5's "Why each part is
//! as it is", what the reading of the indices refuses, the pool (11.3), 11.8's steps, whole functions
//! through the tree, and functions declared together (11.9).
//!
//! Prose and test names count columns from 1; the code counts them from 0.

use std::rc::Rc;

use super::{Placed, descends_at, left_at_a_leaf, place, serve, takes, takes_by_the_calls_choice};
use crate::model::prelude::Prelude;
use crate::model::{ConId, M, Span, Val, VarId};
use crate::sem::{Bound, Hint, Sem, SortOf, Typed};
use crate::state::{
    Carried, ColumnThen, Down, Entry, NodeKind, NodeRecord, Nodes, Part, Parts, Present, Recursion,
    Role, Served, SlotRow, State, Variable,
};
use crate::text::{
    Body, Call, CallArg, CallId, Clause, ClauseId, Form, Function, FunctionId, Named, Pat,
    PatPlace, PatStep, PatVar, Plicity, Unserved,
};
use crate::tree::{Alive, at_the_root};
use crate::why::{Descent, Ended, Why};

// ---- the text, written shortly

fn v(n: u32) -> Pat<M> {
    Pat::Variable {
        name: PatVar(n),
        at: Span(n),
    }
}

fn c(con: ConId, explicit: Vec<Pat<M>>) -> Pat<M> {
    Pat::Con {
        cons: vec![con],
        explicit: explicit.into(),
        named: Vec::new().into(),
        at: Span(0),
    }
}

fn rv(n: u32) -> CallArg<M> {
    CallArg::Variable(PatVar(n), 0)
}

fn rc(con: ConId, explicit: Vec<CallArg<M>>) -> CallArg<M> {
    CallArg::Con {
        cons: vec![con],
        explicit: explicit.into(),
        named: Vec::new().into(),
    }
}

fn call(id: u32, args: Vec<CallArg<M>>) -> Call<M> {
    Call {
        id: CallId(id),
        at: Span(100 + id),
        of: FunctionId(0),
        args,
    }
}

fn clause(id: u32, explicit: Vec<Pat<M>>, calls: Vec<Call<M>>) -> Clause<M> {
    Clause {
        id: ClauseId(id),
        at: Span(0),
        explicit,
        named: Vec::new(),
        body: Body::Term,
        calls,
    }
}

fn function(ty: Val, binders: Vec<Plicity>, clauses: Vec<Clause<M>>) -> Function<M> {
    Function {
        id: FunctionId(0),
        at: Span(0),
        ty,
        explicit: binders.iter().filter(|b| **b == Plicity::Explicit).count(),
        binders,
        clauses,
    }
}

/// `(x₁ : A₁) … → result`, each type given over the values of the earlier binders.
fn pi(
    p: &mut Prelude,
    binders: Vec<(&str, Box<dyn Fn(&mut Prelude, &[Val]) -> Val>)>,
    result: Val,
) -> Val {
    let (mut vars, mut values) = (Vec::new(), Vec::new());
    for (name, ty) in binders {
        let ty = ty(p, &values);
        let (x, value) = p.m.generic(name, ty);
        vars.push(x);
        values.push(value);
    }
    vars.into_iter()
        .rev()
        .fold(result, |cod, x| p.m.pi_value(x, cod))
}

fn all(f: &Function<M>) -> Unserved {
    Unserved {
        own: f
            .clauses
            .iter()
            .flat_map(|c| c.calls.iter().map(|call| call.id))
            .collect(),
        pools: Vec::new(),
    }
}

fn only(ids: &[u32]) -> Unserved {
    Unserved {
        own: ids.iter().map(|id| CallId(*id)).collect(),
        pools: Vec::new(),
    }
}

fn root(p: &mut Prelude, f: &Function<M>) -> State<M> {
    match State::initial(&mut p.m, Form::Clauses, f) {
        Ok(st) => st,
        Err(_) => panic!("the root is refused"),
    }
}

fn key(st: &State<M>, i: usize) -> VarId {
    st.delta[i].key()
}

fn placed(
    p: &mut Prelude,
    f: &Function<M>,
    st: &State<M>,
    column: usize,
    s: &Unserved,
) -> Result<Placed<M>, Why<M>> {
    let alive = at_the_root(st, f);
    match place(&mut p.m, f, st, Some(key(st, column)), &alive, s) {
        Ok(placed) => Ok(placed),
        Err(Ended::Refused(failed)) => Err(failed.into_parts().0),
        Err(Ended::Stopped(_)) => panic!("a judgment stopped"),
    }
}

fn calls_of(serves: &[Served<M>]) -> Vec<u32> {
    serves.iter().map(|served| served.call.0).collect()
}

fn steps_of(served: &Served<M>) -> Vec<(ConId, usize, usize)> {
    served
        .steps
        .iter()
        .map(|d| (d.con, d.field, d.nth))
        .collect()
}

const E: Plicity = Plicity::Explicit;
const I: Plicity = Plicity::Implicit;

// ---- worked example 1 (N2l)

/// `f x zero = zero ; f zero (suc n) = f zero n ; f (suc m) (suc n) = plus (f m (suc n)) (f (suc m) n)`
fn n2l(p: &mut Prelude) -> Function<M> {
    let (zero, suc, nat) = (p.zero, p.suc, p.nat);
    let ty = pi(
        p,
        vec![
            ("x₁", Box::new(move |_, _| nat)),
            ("x₂", Box::new(move |_, _| nat)),
        ],
        nat,
    );
    function(
        ty,
        vec![E, E],
        vec![
            clause(0, vec![v(0), c(zero, vec![])], vec![]),
            clause(
                1,
                vec![c(zero, vec![]), c(suc, vec![v(0)])],
                vec![call(0, vec![rc(zero, vec![]), rv(0)])],
            ),
            clause(
                2,
                vec![c(suc, vec![v(0)]), c(suc, vec![v(1)])],
                vec![
                    call(1, vec![rv(0), rc(suc, vec![rv(1)])]),
                    call(2, vec![rc(suc, vec![rv(0)]), rv(1)]),
                ],
            ),
        ],
    )
}

#[test]
fn n2l_the_root_is_ind_on_column_2_and_the_call_that_is_left_starts_the_reach() {
    let mut p = Prelude::new();
    let f = n2l(&mut p);
    let st = root(&mut p, &f);
    let Ok(Placed::Ind(at)) = placed(&mut p, &f, &st, 1, &all(&f)) else {
        panic!("ind x₂")
    };
    assert_eq!(calls_of(&at.serves), vec![0, 2]);
    assert_eq!(steps_of(&at.serves[0]), vec![(p.suc, 0, 0)]);
    // `f m (suc n)` is left, stands beneath suc's hypothesis, and does not repeat at column 1
    assert_eq!(at.reach, vec![key(&st, 0)]);
    // at column 1, of Σ, the first call writes the pattern again, and so does the third
    assert_eq!(at.serves[0].repeats, vec![0]);
    assert_eq!(at.serves[1].repeats, vec![0]);
}

/// A variable of Δ at a place.
fn entry(b: Bound<M>, role: Role<M>, place: Option<PatPlace<M>>) -> Entry<M> {
    Entry::Variable(Variable {
        bound: b,
        sort: SortOf::Kan(0),
        role,
        place,
    })
}

fn row(b: Bound<M>) -> SlotRow<M> {
    SlotRow {
        held: Carried::new(b.value, Some(b.ty), &Vec::new()),
        own: Some(b.var),
        implicit: false,
        parts: Parts::Whole,
    }
}

#[test]
fn n2l_in_suc_the_inner_node_is_ind_on_the_copy_and_binds_nothing_again() {
    let mut p = Prelude::new();
    let f = n2l(&mut p);
    // n , h , x° ⊢ ℕ
    let mut st = State::empty(Form::Clauses, p.nat);
    let n = Bound::fresh(&mut p.m, p.nat, Hint::Nothing);
    let to_nat = p.m.arrow(p.nat, p.nat);
    let h = Bound::fresh(&mut p.m, to_nat, Hint::Nothing);
    let x = Bound::fresh(&mut p.m, p.nat, Hint::Nothing);
    let node = crate::state::NodeId(0);
    let at_n = PatPlace::column(1).then(PatStep::Con(p.suc, 0));
    st.delta = vec![
        entry(n, Role::Argument, Some(at_n)),
        entry(h, Role::Hypothesis { node, field: 0 }, None),
        entry(x, Role::Copy { node }, Some(PatPlace::column(0))),
    ];
    let column_1 = st.label.add(row(x));
    let inner = st.label.add(row(n));
    let suc_n = p.suc_value(n.value);
    let column_2 = st.label.add(SlotRow {
        held: st.label.held_from_now(suc_n, Some(p.nat)),
        own: None,
        implicit: false,
        parts: Parts::Con(p.suc, vec![inner]),
    });
    st.label.columns = vec![column_1, column_2];
    let alive: Vec<Alive<M>> = [1, 2]
        .iter()
        .map(|&k| {
            let mut alive = Alive::new(ClauseId(k));
            let pattern = f.clauses[k as usize].explicit[0].clone();
            alive.constrain(column_1, pattern, PatPlace::column(0));
            alive
        })
        .collect();
    let Ok(Placed::Ind(at)) = place(&mut p.m, &f, &st, Some(x.var), &alive, &only(&[1])) else {
        panic!("ind x°")
    };
    assert_eq!(calls_of(&at.serves), vec![1]);
    assert!(at.reach.is_empty());
}

// ---- worked example 2 (E4l)

/// `g n v true = zero ; g n nil false = zero ; g n (cons m a nil) false = zero ;
/// g n (cons m a (cons k b u)) false = suc (g k u false)`, A in Γ.
fn e4l(p: &mut Prelude) -> Function<M> {
    e4l_over(p).0
}

/// E4l, with its A.
fn e4l_over(p: &mut Prelude) -> (Function<M>, VarId) {
    let (nil, cons, tt, ff, nat, bool_ty) = (p.nil, p.cons, p.tt, p.ff, p.nat, p.bool_ty);
    let (a_var, a) = p.m.outer("A", p.type0);
    let ty = pi(
        p,
        vec![
            ("n", Box::new(move |_, _| nat)),
            ("v", Box::new(move |p, xs| p.vec_ty(a, xs[0]))),
            ("b", Box::new(move |_, _| bool_ty)),
        ],
        nat,
    );
    let f = function(
        ty,
        vec![E, E, E],
        vec![
            clause(0, vec![v(0), v(1), c(tt, vec![])], vec![]),
            clause(1, vec![v(0), c(nil, vec![]), c(ff, vec![])], vec![]),
            clause(
                2,
                vec![
                    v(0),
                    c(cons, vec![v(1), v(2), c(nil, vec![])]),
                    c(ff, vec![]),
                ],
                vec![],
            ),
            clause(
                3,
                vec![
                    v(0),
                    c(cons, vec![v(1), v(2), c(cons, vec![v(3), v(4), v(5)])]),
                    c(ff, vec![]),
                ],
                vec![call(0, vec![rv(3), rv(5), rc(ff, vec![])])],
            ),
        ],
    );
    (f, a_var)
}

#[test]
fn e4l_rec_on_a_variable_that_is_not_the_split_variable_with_a_reach() {
    let mut p = Prelude::new();
    let f = e4l(&mut p);
    let st = root(&mut p, &f);
    let Ok(Placed::Rec { y, at }) = placed(&mut p, &f, &st, 2, &all(&f)) else {
        panic!("rec v")
    };
    assert_eq!(y, key(&st, 1));
    assert_eq!(at.reach, vec![key(&st, 0)]);
    assert_eq!(calls_of(&at.serves), vec![0]);
    assert_eq!(
        steps_of(&at.serves[0]),
        vec![(p.cons, 2, 0), (p.cons, 2, 0)]
    );
    assert!(at.serves[0].repeats.is_empty());
    // one yes for each parameter of Vec (11.5, premise 1)
    assert_eq!(at.parameters.len(), 1);
}

// ---- 11.5, "Why each part is as it is"

#[test]
fn a_call_that_is_left_beneath_a_case_with_no_hypothesis_is_not_counted() {
    // D (x : ℕ) : Type ; dz : D x ; ds : D x → D x
    // f x (ds v) = f x v ; f zero dz = zero ; f (suc m) dz = f m dz
    let mut p = Prelude::new();
    let (x, x_value) = p.m.generic("x", p.nat);
    let d = p.m.declare_data("D", 0, vec![x], vec![]);
    let dz = p.m.declare_con(d, "dz", vec![], vec![]);
    let d_x = p.m.data_value(d, vec![x_value], vec![]);
    let (r, _) = p.m.generic("r", d_x);
    let ds = p.m.declare_con(d, "ds", vec![(r, false)], vec![]);
    let (zero, suc, nat) = (p.zero, p.suc, p.nat);
    let ty = pi(
        &mut p,
        vec![
            ("x", Box::new(move |_, _| nat)),
            (
                "y",
                Box::new(move |p, xs| p.m.data_value(d, vec![xs[0]], vec![])),
            ),
        ],
        nat,
    );
    let f = function(
        ty,
        vec![E, E],
        vec![
            clause(
                0,
                vec![v(0), c(ds, vec![v(1)])],
                vec![call(0, vec![rv(0), rv(1)])],
            ),
            clause(1, vec![c(zero, vec![]), c(dz, vec![])], vec![]),
            clause(
                2,
                vec![c(suc, vec![v(0)]), c(dz, vec![])],
                vec![call(1, vec![rv(0), rc(dz, vec![])])],
            ),
        ],
    );
    let st = root(&mut p, &f);
    let Ok(Placed::Ind(at)) = placed(&mut p, &f, &st, 1, &all(&f)) else {
        panic!("ind y")
    };
    assert_eq!(calls_of(&at.serves), vec![0]);
    assert!(
        at.reach.is_empty(),
        "x, on which ps depends, is not generalized"
    );
}

/// `length {A} {n} (cons m x xs) = suc (length xs)`
fn length(p: &mut Prelude) -> Function<M> {
    let (cons, nil, nat, type0) = (p.cons, p.nil, p.nat, p.type0);
    let ty = pi(
        p,
        vec![
            ("A", Box::new(move |_, _| type0)),
            ("n", Box::new(move |_, _| nat)),
            ("v", Box::new(move |p, xs| p.vec_ty(xs[0], xs[1]))),
        ],
        nat,
    );
    function(
        ty,
        vec![I, I, E],
        vec![
            clause(0, vec![c(nil, vec![])], vec![]),
            clause(
                1,
                vec![c(cons, vec![v(0), v(1), v(2)])],
                vec![call(0, vec![CallArg::Blank, CallArg::Blank, rv(2)])],
            ),
        ],
    )
}

#[test]
fn length_the_index_and_not_the_text_tells_the_two_blanks_apart() {
    let mut p = Prelude::new();
    let f = length(&mut p);
    let st = root(&mut p, &f);
    let Ok(Placed::Ind(at)) = placed(&mut p, &f, &st, 2, &all(&f)) else {
        panic!("ind v")
    };
    assert_eq!(at.reach, vec![key(&st, 1)], "n, and not A");
    assert_eq!(at.serves[0].repeats, vec![1]);
    // (11.8, 5's `refl` holds what a call has at n to the part's own index)
    assert_eq!(at.pinned, vec![key(&st, 1)]);
}

/// `f : Θ → ℕ` with the one clause `f … (fs k i) = f _ … i` on a last column at `Fin t`.
fn on_fin(
    p: &mut Prelude,
    before: Vec<(&str, Box<dyn Fn(&mut Prelude, &[Val]) -> Val>)>,
    index: Box<dyn Fn(&mut Prelude, &[Val]) -> Val>,
) -> Function<M> {
    let (fin, fs, nat) = (p.fin, p.fs, p.nat);
    let n = before.len() as u32;
    let mut binders = before;
    binders.push((
        "y",
        Box::new(move |p, xs| {
            let t = index(p, xs);
            p.m.data_value(fin, vec![], vec![t])
        }),
    ));
    let ty = pi(p, binders, nat);
    let mut patterns: Vec<Pat<M>> = (0..n).map(v).collect();
    patterns.push(c(fs, vec![v(n), v(n + 1)]));
    let mut args = vec![CallArg::Blank; n as usize];
    args.push(rv(n + 1));
    function(
        ty,
        vec![E; n as usize + 1],
        vec![clause(0, patterns, vec![call(0, args)])],
    )
}

#[test]
fn an_index_is_read_down_through_a_constructor() {
    let mut p = Prelude::new();
    let nat = p.nat;
    let f = on_fin(
        &mut p,
        vec![
            ("a", Box::new(move |_, _| nat)),
            ("n", Box::new(move |_, _| nat)),
        ],
        Box::new(|p, xs| p.suc_value(xs[1])),
    );
    let st = root(&mut p, &f);
    let Ok(Placed::Ind(at)) = placed(&mut p, &f, &st, 2, &all(&f)) else {
        panic!("ind y")
    };
    assert_eq!(at.reach, vec![key(&st, 1)]);
}

#[test]
fn an_index_over_gamma_names_nothing() {
    let mut p = Prelude::new();
    let nat = p.nat;
    let endo = p.m.arrow(nat, nat);
    let (_, k) = p.m.outer("k", endo);
    let (_, a) = p.m.outer("a", nat);
    let f = on_fin(
        &mut p,
        vec![("x", Box::new(move |_, _| nat))],
        Box::new(move |p, _| p.m.apply(k, a).unwrap_or_else(|_| panic!("a stop"))),
    );
    let st = root(&mut p, &f);
    let Ok(Placed::Ind(at)) = placed(&mut p, &f, &st, 1, &all(&f)) else {
        panic!("ind y")
    };
    assert!(at.reach.is_empty());
}

#[test]
fn a_neutral_index_over_the_functions_own_argument_is_refused() {
    // g : (x : ℕ) → Fin (k x) → ℕ, k in Γ
    let mut p = Prelude::new();
    let nat = p.nat;
    let endo = p.m.arrow(nat, nat);
    let (_, k) = p.m.outer("k", endo);
    let f = on_fin(
        &mut p,
        vec![("x", Box::new(move |_, _| nat))],
        Box::new(move |p, xs| p.m.apply(k, xs[0]).unwrap_or_else(|_| panic!("a stop"))),
    );
    let st = root(&mut p, &f);
    let Err(Why::IndexLeaf { path, .. }) = placed(&mut p, &f, &st, 1, &all(&f)) else {
        panic!("11.5, the indices, 5")
    };
    assert!(path.index == 0 && path.path.is_empty());
}

#[test]
fn an_index_variable_on_which_ps_depends_too_is_refused_at_premise_1() {
    // D (p : ℕ) : ℕ → Type ; d1 : (k : ℕ) → D p k → D p (suc k) ; f a (d1 k r) = f _ r at D a a
    let mut p = Prelude::new();
    let (param, param_value) = p.m.generic("p", p.nat);
    let (index, _) = p.m.generic("i", p.nat);
    let d = p.m.declare_data("D", 0, vec![param], vec![index]);
    let (k, k_value) = p.m.generic("k", p.nat);
    let d_k = p.m.data_value(d, vec![param_value], vec![k_value]);
    let (r, _) = p.m.generic("r", d_k);
    let suc_k = p.suc_value(k_value);
    let d1 =
        p.m.declare_con(d, "d1", vec![(k, false), (r, false)], vec![suc_k]);
    let nat = p.nat;
    let ty = pi(
        &mut p,
        vec![
            ("a", Box::new(move |_, _| nat)),
            (
                "y",
                Box::new(move |p, xs| p.m.data_value(d, vec![xs[0]], vec![xs[0]])),
            ),
        ],
        nat,
    );
    let f = function(
        ty,
        vec![E, E],
        vec![clause(
            0,
            vec![v(0), c(d1, vec![v(1), v(2)])],
            vec![call(0, vec![CallArg::Blank, rv(2)])],
        )],
    );
    let st = root(&mut p, &f);
    let Err(Why::ParametersInTheReach { parameter, .. }) = placed(&mut p, &f, &st, 1, &all(&f))
    else {
        panic!("11.5, 1")
    };
    assert_eq!(parameter, 0);
}

// ---- Law 2, and its one exception (11, "Stability")

/// What `place` says, in positions: the form, y, the reach, and each served call with its steps.
fn shape(placed: &Placed<M>, st: &State<M>) -> (u8, Option<usize>, Vec<usize>, Vec<(u32, usize)>) {
    let positions = |at: &crate::deriv::NodeAt<M>| {
        let reach = at.reach.iter().filter_map(|x| st.position(*x)).collect();
        let serves = at
            .serves
            .iter()
            .map(|x| (x.call.0, x.steps.len()))
            .collect();
        (reach, serves)
    };
    match placed {
        Placed::Nothing => (0, None, Vec::new(), Vec::new()),
        Placed::InsideACube(..) => panic!("no test has such a cube"),
        Placed::Ind(at) => {
            let (reach, serves) = positions(at);
            (1, None, reach, serves)
        }
        Placed::Rec { y, at } => {
            let (reach, serves) = positions(at);
            (2, st.position(*y), reach, serves)
        }
    }
}

#[test]
fn at_an_instance_of_gamma_the_search_says_the_same() {
    // E4l at A := ℕ
    let mut p = Prelude::new();
    let (mut f, a) = e4l_over(&mut p);
    let st = root(&mut p, &f);
    let base = placed(&mut p, &f, &st, 2, &all(&f)).ok().unwrap();
    let base = shape(&base, &st);
    f.ty =
        p.m.instance(f.ty, &[(a, p.nat)])
            .unwrap_or_else(|_| panic!("a stop"));
    let st = root(&mut p, &f);
    let instance = placed(&mut p, &f, &st, 2, &all(&f)).ok().unwrap();
    assert_eq!(base, shape(&instance, &st));
    assert_eq!(base, (2, Some(1), vec![0], vec![(0, 2)]));
}

#[test]
fn a_variable_at_an_index_whose_type_gets_one_element_no_longer_counts() {
    // W (F : Type 0) : F → Type 0 ; w1 : (t : F) → W F t → W F t
    // f x z (w1 t r) (cons m a u) = f x _ r u   at (x : F) (z : ℕ) (y : W F x) (v : Vec ℕ z) → ℕ
    let mut p = Prelude::new();
    let (param, param_value) = p.m.generic("F", p.type0);
    let (index, _) = p.m.generic("i", param_value);
    let w = p.m.declare_data("W", 0, vec![param], vec![index]);
    let (t, t_value) = p.m.generic("t", param_value);
    let w_t = p.m.data_value(w, vec![param_value], vec![t_value]);
    let (r, _) = p.m.generic("r", w_t);
    let w1 =
        p.m.declare_con(w, "w1", vec![(t, false), (r, false)], vec![t_value]);
    let (f_var, f_value) = p.m.outer("F", p.type0);
    let (nat, cons) = (p.nat, p.cons);
    let ty = pi(
        &mut p,
        vec![
            ("x", Box::new(move |_, _| f_value)),
            ("z", Box::new(move |_, _| nat)),
            (
                "y",
                Box::new(move |p, xs| p.m.data_value(w, vec![f_value], vec![xs[0]])),
            ),
            ("v", Box::new(move |p, xs| p.vec_ty(nat, xs[1]))),
        ],
        nat,
    );
    let mut f = function(
        ty,
        vec![E; 4],
        vec![clause(
            0,
            vec![
                v(0),
                v(1),
                c(w1, vec![v(2), v(3)]),
                c(cons, vec![v(4), v(5), v(6)]),
            ],
            vec![call(0, vec![rv(0), CallArg::Blank, rv(3), rv(6)])],
        )],
    );
    // at an open F the index x starts the reach, and z is inside it
    let st = root(&mut p, &f);
    let Ok(Placed::Ind(at)) = placed(&mut p, &f, &st, 2, &all(&f)) else {
        panic!("ind y")
    };
    assert_eq!(at.reach, vec![key(&st, 0), key(&st, 1)]);
    // at F := ⊤ the reach is empty: the one exception (1.4)
    f.ty =
        p.m.instance(f.ty, &[(f_var, p.top)])
            .unwrap_or_else(|_| panic!("a stop"));
    let st = root(&mut p, &f);
    let Ok(Placed::Ind(at)) = placed(&mut p, &f, &st, 2, &all(&f)) else {
        panic!("ind y")
    };
    assert!(at.reach.is_empty());
}

#[test]
fn an_index_at_a_type_with_one_element_names_nothing_however_it_is_spelled() {
    // D (k : ℕ) : (Fin k → ⊤) → Type 0 ; d1 : (g' g'' : Fin k → ⊤) → D k g' → D k g''.   Γ = h : (k : ℕ) → Fin k → ⊤
    // f k g (d1 g' g'' r) = f k _ r   at (k : ℕ) (g : Fin k → ⊤) (y : D k t) → ℕ,   t being g, or h k
    // The index's TYPE names k, so step 1 says no. The type has one element, so g ≡ h k, and the two
    // signatures convert: the value is not read (11.5, 1a; 2.3), and the reach is empty at both.
    let mut p = Prelude::new();
    let (nat, top, fin) = (p.nat, p.top, p.fin);
    let to_top = move |p: &mut Prelude, k: Val| {
        let fin_k = p.m.data_value(fin, vec![], vec![k]);
        p.m.arrow(fin_k, top)
    };
    let (param, k) = p.m.generic("k", nat);
    let at_k = to_top(&mut p, k);
    let (index, _) = p.m.generic("i", at_k);
    let d = p.m.declare_data("D", 0, vec![param], vec![index]);
    let (g1, g1_value) = p.m.generic("g'", at_k);
    let (g2, g2_value) = p.m.generic("g''", at_k);
    let d_g1 = p.m.data_value(d, vec![k], vec![g1_value]);
    let (r, _) = p.m.generic("r", d_g1);
    let fields = vec![(g1, false), (g2, false), (r, false)];
    let d1 = p.m.declare_con(d, "d1", fields, vec![g2_value]);
    let (hk, hk_value) = p.m.generic("k", nat);
    let cod = to_top(&mut p, hk_value);
    let h_ty = p.m.pi_value(hk, cod);
    let (_, h) = p.m.outer("h", h_ty);
    for spelled_by_h in [false, true] {
        let ty = pi(
            &mut p,
            vec![
                ("k", Box::new(move |_, _| nat)),
                ("g", Box::new(move |p, xs| to_top(p, xs[0]))),
                (
                    "y",
                    Box::new(move |p, xs| {
                        let t = match spelled_by_h {
                            true => p.m.apply(h, xs[0]).unwrap_or_else(|_| panic!("a stop")),
                            false => xs[1],
                        };
                        p.m.data_value(d, vec![xs[0]], vec![t])
                    }),
                ),
            ],
            nat,
        );
        let f = function(
            ty,
            vec![E; 3],
            vec![clause(
                0,
                vec![v(0), v(1), c(d1, vec![v(2), v(3), v(4)])],
                vec![call(0, vec![rv(0), CallArg::Blank, rv(4)])],
            )],
        );
        let st = root(&mut p, &f);
        let Ok(Placed::Ind(at)) = placed(&mut p, &f, &st, 2, &all(&f)) else {
            panic!("ind y")
        };
        assert!(at.reach.is_empty());
    }
}

// ---- some further functions: the node and the reach at the root

#[test]
fn course_of_values_sibling_neutral() {
    // P = pr : ℕ → Bool → P.  g q (pr m b) zero = … ; g q (pr m b) (suc zero) = … ;
    // g q (pr m b) (suc (suc n)) = g q q n.
    // The node is rec on column 3, two steps down, with column 2 for its reach; column 1 repeats.
    let mut p = Prelude::new();
    let pair = p.m.declare_data("P", 0, vec![], vec![]);
    let pair_ty = p.m.data_value(pair, vec![], vec![]);
    let (m, _) = p.m.generic("m", p.nat);
    let (b, _) = p.m.generic("b", p.bool_ty);
    let pr =
        p.m.declare_con(pair, "pr", vec![(m, false), (b, false)], vec![]);
    let (nat, zero, suc) = (p.nat, p.zero, p.suc);
    let ty = pi(
        &mut p,
        vec![
            ("q", Box::new(move |_, _| pair_ty)),
            ("r", Box::new(move |_, _| pair_ty)),
            ("n", Box::new(move |_, _| nat)),
        ],
        nat,
    );
    let second = || c(pr, vec![v(1), v(2)]);
    let f = function(
        ty,
        vec![E; 3],
        vec![
            clause(0, vec![v(0), second(), c(zero, vec![])], vec![]),
            clause(
                1,
                vec![v(0), second(), c(suc, vec![c(zero, vec![])])],
                vec![],
            ),
            clause(
                2,
                vec![v(0), second(), c(suc, vec![c(suc, vec![v(3)])])],
                vec![call(0, vec![rv(0), rv(0), rv(3)])],
            ),
        ],
    );
    let st = root(&mut p, &f);
    let found = placed(&mut p, &f, &st, 1, &all(&f)).ok().unwrap();
    assert_eq!(shape(&found, &st), (2, Some(2), vec![1], vec![(0, 2)]));
}

#[test]
fn a_difference_seen_late() {
    // late (suc n) (suc m) = … late ‹other› m …
    // The node is rec on column 2, with column 1 for its reach.
    let mut p = Prelude::new();
    let (nat, zero, suc) = (p.nat, p.zero, p.suc);
    let ty = pi(
        &mut p,
        vec![
            ("a", Box::new(move |_, _| nat)),
            ("b", Box::new(move |_, _| nat)),
        ],
        nat,
    );
    let z = || c(zero, vec![]);
    let f = function(
        ty,
        vec![E; 2],
        vec![
            clause(0, vec![z(), z()], vec![]),
            clause(1, vec![z(), c(suc, vec![v(0)])], vec![]),
            clause(2, vec![c(suc, vec![v(0)]), z()], vec![]),
            clause(
                3,
                vec![c(suc, vec![v(0)]), c(suc, vec![v(1)])],
                vec![call(0, vec![CallArg::Other, rv(1)])],
            ),
        ],
    );
    let st = root(&mut p, &f);
    let found = placed(&mut p, &f, &st, 0, &all(&f)).ok().unwrap();
    assert_eq!(shape(&found, &st), (2, Some(1), vec![0], vec![(0, 1)]));
}

#[test]
fn a_call_with_another_constructor_at_a_kept_argument() {
    // D : ℕ → Type 0 ; dd2 dd3 : (k : ℕ) → D k.   f : (y : ℕ) → D (suc y) → ℕ → ℕ
    // f y (dd2 _) (suc m) = … f ‹other› (dd3 ‹other›) m …
    // The node is rec on column 3, with y and d for its reach.
    let mut p = Prelude::new();
    let (index, _) = p.m.generic("i", p.nat);
    let d = p.m.declare_data("D", 0, vec![], vec![index]);
    let (k, k_value) = p.m.generic("k", p.nat);
    let dd2 = p.m.declare_con(d, "dd2", vec![(k, false)], vec![k_value]);
    let (k, k_value) = p.m.generic("k", p.nat);
    let dd3 = p.m.declare_con(d, "dd3", vec![(k, false)], vec![k_value]);
    let (nat, zero, suc) = (p.nat, p.zero, p.suc);
    let ty = pi(
        &mut p,
        vec![
            ("y", Box::new(move |_, _| nat)),
            (
                "d",
                Box::new(move |p, xs| {
                    let index = p.suc_value(xs[0]);
                    p.m.data_value(d, vec![], vec![index])
                }),
            ),
            ("n", Box::new(move |_, _| nat)),
        ],
        nat,
    );
    let blank = || Pat::blank(Span(0));
    let f = function(
        ty,
        vec![E; 3],
        vec![
            clause(
                0,
                vec![v(0), c(dd2, vec![blank()]), c(zero, vec![])],
                vec![],
            ),
            clause(
                1,
                vec![v(0), c(dd2, vec![blank()]), c(suc, vec![v(1)])],
                vec![call(
                    0,
                    vec![CallArg::Other, rc(dd3, vec![CallArg::Other]), rv(1)],
                )],
            ),
            clause(
                2,
                vec![v(0), c(dd3, vec![blank()]), c(zero, vec![])],
                vec![],
            ),
            clause(
                3,
                vec![v(0), c(dd3, vec![blank()]), c(suc, vec![v(1)])],
                vec![],
            ),
        ],
    );
    let st = root(&mut p, &f);
    let found = placed(&mut p, &f, &st, 1, &all(&f)).ok().unwrap();
    assert_eq!(shape(&found, &st), (2, Some(2), vec![0, 1], vec![(0, 1)]));
}

// ---- 11.3, 3 and 11.4 at a type with no `Below`

/// `f zero = zero ; f (suc zero) = zero ; f (suc (suc n)) = f n`, or with `f (suc n)` for the call.
fn two_deep(p: &mut Prelude, one_deep: bool) -> Function<M> {
    let (nat, zero, suc) = (p.nat, p.zero, p.suc);
    let ty = pi(p, vec![("x", Box::new(move |_, _| nat))], nat);
    let arg = if one_deep {
        rc(suc, vec![rv(0)])
    } else {
        rv(0)
    };
    function(
        ty,
        vec![E],
        vec![
            clause(0, vec![c(zero, vec![])], vec![]),
            clause(1, vec![c(suc, vec![c(zero, vec![])])], vec![]),
            clause(
                2,
                vec![c(suc, vec![c(suc, vec![v(0)])])],
                vec![call(0, vec![arg])],
            ),
        ],
    )
}

#[test]
fn at_the_split_variable_of_a_type_with_no_below_the_node_is_ind_and_a_deeper_call_is_refused() {
    use crate::sem::ClosedBy;
    let mut p = Prelude::new();
    p.m.close_below(p.nat_sort, ClosedBy::PathConstructor);
    let f = two_deep(&mut p, true);
    let st = root(&mut p, &f);
    assert!(matches!(
        placed(&mut p, &f, &st, 0, &all(&f)),
        Ok(Placed::Ind(_))
    ));
    let f = two_deep(&mut p, false);
    let st = root(&mut p, &f);
    let Err(Why::NoBelow {
        depth, closed_by, ..
    }) = placed(&mut p, &f, &st, 0, &all(&f))
    else {
        panic!("11.4")
    };
    assert!(depth == 2 && closed_by == ClosedBy::PathConstructor);
}

#[test]
fn a_candidate_that_is_not_the_split_variable_is_passed_over_where_its_type_has_no_below() {
    // late's shape: the tree splits column 1, the call descends at column 2
    use crate::sem::ClosedBy;
    let mut p = Prelude::new();
    let (nat, zero, suc) = (p.nat, p.zero, p.suc);
    let ty = pi(
        &mut p,
        vec![
            ("a", Box::new(move |_, _| nat)),
            ("b", Box::new(move |_, _| nat)),
        ],
        nat,
    );
    let f = function(
        ty,
        vec![E; 2],
        vec![
            clause(0, vec![c(zero, vec![]), v(0)], vec![]),
            clause(
                1,
                vec![c(suc, vec![v(0)]), c(suc, vec![v(1)])],
                vec![call(0, vec![CallArg::Local, rv(1)])],
            ),
        ],
    );
    let mut st = root(&mut p, &f);
    assert!(matches!(
        placed(&mut p, &f, &st, 0, &all(&f)),
        Ok(Placed::Rec { .. })
    ));
    p.m.close_below(p.nat_sort, ClosedBy::PathConstructor);
    assert!(matches!(
        placed(&mut p, &f, &st, 0, &all(&f)),
        Ok(Placed::Nothing)
    ));
    // and the refusal at a leaf tells it, in the second run
    let telescope = crate::split::telescope(&st, 0, &[]);
    st.record_node(NodeRecord {
        kind: NodeKind::Split,
        at: Span(0),
        telescope,
        columns: st.columns_now(),
    });
    for second_run in [false, true] {
        p.m.second_run = second_run;
        let (why, ..) = left_at_a_leaf(&mut p.m, &f, &st, &all(&f)).into_parts();
        let Why::NotStructural {
            passed,
            bound_by_a_local_elim,
            ..
        } = why
        else {
            panic!("11.3, 6")
        };
        assert!(bound_by_a_local_elim);
        assert_eq!(passed.len(), usize::from(second_run));
        assert!(passed.iter().all(|passed| {
            passed.why == crate::why::PassedWhy::NoBelow(ClosedBy::PathConstructor)
                && passed.candidate.var == key(&st, 1)
        }));
    }
}

// ---- 11.3: the pool

#[test]
fn beneath_a_pool_a_case_places_the_node_that_its_neighbors_calls_ask_for() {
    // f zero (suc n) = zero ; f (suc m) (suc n) = f (suc m) n, in the case `zero` of a split of x that
    // is taken to stand at a higher inductive type: v stands after x's place.
    let mut p = Prelude::new();
    let (zero, suc, nat) = (p.zero, p.suc, p.nat);
    let ty = pi(
        &mut p,
        vec![
            ("x", Box::new(move |_, _| nat)),
            ("v", Box::new(move |_, _| nat)),
        ],
        nat,
    );
    let f = function(
        ty,
        vec![E, E],
        vec![
            clause(0, vec![c(zero, vec![]), c(suc, vec![v(0)])], vec![]),
            clause(
                1,
                vec![c(suc, vec![v(0)]), c(suc, vec![v(1)])],
                vec![call(0, vec![rc(suc, vec![rv(0)]), rv(1)])],
            ),
        ],
    );
    let mut st = root(&mut p, &f);
    let telescope = crate::split::telescope(&st, 0, &[]);
    st.record_node(NodeRecord {
        kind: NodeKind::Split,
        at: Span(0),
        telescope,
        columns: st.columns_now(),
    });
    st.take_out(key(&st, 0));
    let alone = only(&[]);
    assert!(matches!(
        placed(&mut p, &f, &st, 0, &alone),
        Ok(Placed::Nothing)
    ));
    let pooled = Unserved {
        own: Vec::new(),
        pools: vec![crate::text::Pool {
            node: 0,
            calls: vec![CallId(0)],
        }],
    };
    let Ok(Placed::Ind(at)) = placed(&mut p, &f, &st, 0, &pooled) else {
        panic!("ind v, as in the neighbor's case")
    };
    assert_eq!(calls_of(&at.serves), vec![0]);
}

#[test]
fn at_a_cases_own_field_the_cases_own_calls_alone_are_read() {
    // S = north | merid ℕ (standing for Susp ℕ; the model has no dimension) ; W = e | w ℕ.
    // f north (w (suc n)) = f north (w n) ; f (merid a) (w (suc n)) = f (merid a) (w n)
    // In merid's case, at the split of n: a , n. The neighbor's call writes `north` where a's place lies
    // beneath `merid`, so it is not defined there. Were it read there, a would be named, and with the cube
    // between a and n the node would be refused (ReachNotMovable).
    let mut p = Prelude::new();
    let susp = p.m.declare_data("S", 0, vec![], vec![]);
    let susp_ty = p.m.data_value(susp, vec![], vec![]);
    let north = p.m.declare_con(susp, "north", vec![], vec![]);
    let (a, _) = p.m.generic("a", p.nat);
    let merid = p.m.declare_con(susp, "merid", vec![(a, false)], vec![]);
    let wrap = p.m.declare_data("W", 0, vec![], vec![]);
    let wrap_ty = p.m.data_value(wrap, vec![], vec![]);
    let (k, _) = p.m.generic("k", p.nat);
    let w = p.m.declare_con(wrap, "w", vec![(k, false)], vec![]);
    let (nat, suc) = (p.nat, p.suc);
    let ty = pi(
        &mut p,
        vec![
            ("x", Box::new(move |_, _| susp_ty)),
            ("v", Box::new(move |_, _| wrap_ty)),
        ],
        nat,
    );
    let f = function(
        ty,
        vec![E, E],
        vec![
            clause(
                0,
                vec![c(north, vec![]), c(w, vec![c(suc, vec![v(0)])])],
                vec![call(0, vec![rc(north, vec![]), rc(w, vec![rv(0)])])],
            ),
            clause(
                1,
                vec![c(merid, vec![v(0)]), c(w, vec![c(suc, vec![v(1)])])],
                vec![call(1, vec![rc(merid, vec![rv(0)]), rc(w, vec![rv(1)])])],
            ),
        ],
    );
    // the record of N₀, the split of x, at the root; then merid's case after the split of v: a , n
    let mut st = root(&mut p, &f);
    let telescope = crate::split::telescope(&st, 0, &[]);
    st.record_node(NodeRecord {
        kind: NodeKind::Split,
        at: Span(0),
        telescope,
        columns: st.columns_now(),
    });
    let a = Bound::fresh(&mut p.m, nat, Hint::Nothing);
    let n = Bound::fresh(&mut p.m, nat, Hint::Nothing);
    let at_a = PatPlace::column(0).then(PatStep::Con(merid, 0));
    let at_n = PatPlace::column(1).then(PatStep::Con(w, 0));
    st.delta = vec![
        entry(a, Role::Argument, Some(at_a)),
        entry(n, Role::Argument, Some(at_n.clone())),
    ];
    let slot = st.label.add(row(n));
    let mut alive = Alive::new(ClauseId(1));
    alive.constrain(slot, c(suc, vec![v(1)]), at_n);
    let own = only(&[1]);
    let Ok(Placed::Ind(at)) = place(&mut p.m, &f, &st, Some(n.var), &[alive.clone()], &own) else {
        panic!("ind n")
    };
    assert!(at.reach.is_empty(), "the case's own call repeats at a");
    let pooled = Unserved {
        own: vec![CallId(1)],
        pools: vec![crate::text::Pool {
            node: 0,
            calls: vec![CallId(0), CallId(1)],
        }],
    };
    let Ok(Placed::Ind(at)) = place(&mut p.m, &f, &st, Some(n.var), &[alive], &pooled) else {
        panic!("ind n")
    };
    assert_eq!(calls_of(&at.serves), vec![0, 1]);
    assert!(at.reach.is_empty(), "as by the case's own call");

    // At a tree node on the case's own field a, an earlier entry, the later n is not taken, though
    // by the pool it is a candidate; nor at a leaf or an opening.
    for own_variable in [Some(a.var), None] {
        assert!(matches!(
            place(&mut p.m, &f, &st, own_variable, &[], &pooled),
            Ok(Placed::Nothing)
        ));
    }
}

#[test]
fn the_later_part_of_the_path_restricts_the_pool_and_a_later_node_takes_out_of_it() {
    // f north (suc m) (suc k) = f north (suc m) k, the one clause, over x , m , k. In a case of the split of x
    // the call is pooled. Beneath a split of m that has taken `zero`, the call, whose clause writes `suc` there,
    // is not in S⁺(N); beneath `suc` it is. Once a later node above has served it, it is out of the pool.
    let mut p = Prelude::new();
    let two = p.m.declare_data("S", 0, vec![], vec![]);
    let two_ty = p.m.data_value(two, vec![], vec![]);
    let north = p.m.declare_con(two, "north", vec![], vec![]);
    let (nat, zero, suc) = (p.nat, p.zero, p.suc);
    let ty = pi(
        &mut p,
        vec![
            ("x", Box::new(move |_, _| two_ty)),
            ("m", Box::new(move |_, _| nat)),
            ("k", Box::new(move |_, _| nat)),
        ],
        nat,
    );
    let f = function(
        ty,
        vec![E; 3],
        vec![clause(
            0,
            vec![c(north, vec![]), c(suc, vec![v(0)]), c(suc, vec![v(1)])],
            vec![call(
                0,
                vec![rc(north, vec![]), rc(suc, vec![rv(0)]), rv(1)],
            )],
        )],
    );
    let mut st = root(&mut p, &f);
    let record = |st: &State<M>, in_hand: usize| NodeRecord {
        kind: NodeKind::Split,
        at: Span(0),
        telescope: crate::split::telescope(st, in_hand, &[]),
        columns: st.columns_now(),
    };
    let n0 = record(&st, 0);
    st.record_node(n0);
    st.take_out(key(&st, 0));
    let pooled = Unserved {
        own: Vec::new(),
        pools: vec![crate::text::Pool {
            node: 0,
            calls: vec![CallId(0)],
        }],
    };
    // at the split of k, with m not yet split: the call is in S⁺(N)
    assert!(matches!(
        placed(&mut p, &f, &st, 1, &pooled),
        Ok(Placed::Ind(_))
    ));
    // the path splits m, and takes `zero` or `suc`
    for (taken, is_there) in [(zero, false), (suc, true)] {
        let mut st = st.clone();
        let split_of_m = record(&st, 0);
        st.record_node(split_of_m);
        let slot = st.label.columns[1];
        st.take_out(key(&st, 0));
        st.label.row_mut(slot).parts = Parts::Con(taken, Vec::new());
        let found = placed(&mut p, &f, &st, 0, &pooled);
        assert_eq!(matches!(found, Ok(Placed::Ind(_))), is_there);
    }
    // a later node above has served it
    let mut served_above = record(&st, 1);
    served_above.kind = NodeKind::Rec(Recursion {
        sort: p.nat_sort,
        place: PatPlace::column(2),
        serves: vec![Served {
            call: CallId(0),
            steps: Vec::new(),
            applied: 0,
            repeats: Vec::new(),
            of: 0,
        }],
        indices: Vec::new(),
        goal: p.nat,
        block: None,
        pinned: Vec::new(),
        solved: Vec::new(),
    });
    st.record_node(served_above);
    assert!(matches!(
        placed(&mut p, &f, &st, 1, &pooled),
        Ok(Placed::Nothing)
    ));
}

/// x : S (north | south | merid ℕ, standing for a type with a path constructor), then the later columns.
/// It gives the state in a case of N₀, the split of x, with x gone and N₀ recorded, and the pool.
fn beneath_a_split_of_column_1(p: &mut Prelude, f: &Function<M>) -> (State<M>, Unserved) {
    let mut st = root(p, f);
    let telescope = crate::split::telescope(&st, 0, &[]);
    st.record_node(NodeRecord {
        kind: NodeKind::Split,
        at: Span(0),
        telescope,
        columns: st.columns_now(),
    });
    st.take_out(key(&st, 0));
    let pooled = Unserved {
        own: Vec::new(),
        pools: vec![crate::text::Pool {
            node: 0,
            calls: all(f).own,
        }],
    };
    (st, pooled)
}

fn three_cases(p: &mut Prelude) -> (Val, ConId, ConId, ConId) {
    let sort = p.m.declare_data("S", 0, vec![], vec![]);
    let ty = p.m.data_value(sort, vec![], vec![]);
    let north = p.m.declare_con(sort, "north", vec![], vec![]);
    let south = p.m.declare_con(sort, "south", vec![], vec![]);
    let (a, _) = p.m.generic("a", p.nat);
    let merid = p.m.declare_con(sort, "merid", vec![(a, false)], vec![]);
    (ty, north, south, merid)
}

#[test]
fn a_later_candidate_wants_a_clause_alive_that_writes_a_constructor_there() {
    // f north (suc n) b = f north n b ; f south y true = zero ; f south y false = zero.
    // In south's case N splits b, which is later; by the pool y is a candidate; south's own clauses never
    // touch y. Taken there, a type of y's that is blocked on Γ would pass it over at the base and not at an
    // instance, against Law 2. So it is not taken, whatever y's type is.
    let mut p = Prelude::new();
    let (ty_x, north, south, _) = three_cases(&mut p);
    let (nat, bool_ty, suc, tt, ff) = (p.nat, p.bool_ty, p.suc, p.tt, p.ff);
    let ty = pi(
        &mut p,
        vec![
            ("x", Box::new(move |_, _| ty_x)),
            ("y", Box::new(move |_, _| nat)),
            ("b", Box::new(move |_, _| bool_ty)),
        ],
        nat,
    );
    let f = function(
        ty,
        vec![E; 3],
        vec![
            clause(
                0,
                vec![c(north, vec![]), c(suc, vec![v(0)]), v(1)],
                vec![call(0, vec![rc(north, vec![]), rv(0), rv(1)])],
            ),
            clause(1, vec![c(south, vec![]), v(0), c(tt, vec![])], vec![]),
            clause(2, vec![c(south, vec![]), v(0), c(ff, vec![])], vec![]),
        ],
    );
    let (st, pooled) = beneath_a_split_of_column_1(&mut p, &f);
    let in_case = |ids: &[u32]| -> Vec<Alive<M>> {
        (at_the_root(&st, &f).into_iter())
            .filter(|a| ids.contains(&a.clause.0))
            .collect()
    };
    let b = key(&st, 1);
    assert!(matches!(
        place(&mut p.m, &f, &st, Some(b), &in_case(&[1, 2]), &pooled),
        Ok(Placed::Nothing)
    ));
    // in north's own case, at the split of y, it is taken
    let y = key(&st, 0);
    assert!(matches!(
        place(&mut p.m, &f, &st, Some(y), &in_case(&[0]), &pooled),
        Ok(Placed::Ind(_))
    ));
}

#[test]
fn a_call_that_descends_at_its_own_cases_field_is_left_out_of_the_pool() {
    // t (merid (suc m)) n = t (merid m) (suc n) ; t north (suc n) = t north n.
    // The first is for a node on merid's own field. It does neither at n; in the pool it would bar n in north.
    let mut p = Prelude::new();
    let (ty_x, north, _, merid) = three_cases(&mut p);
    let (nat, suc) = (p.nat, p.suc);
    let ty = pi(
        &mut p,
        vec![
            ("x", Box::new(move |_, _| ty_x)),
            ("n", Box::new(move |_, _| nat)),
        ],
        nat,
    );
    let f = function(
        ty,
        vec![E; 2],
        vec![
            clause(
                0,
                vec![c(merid, vec![c(suc, vec![v(0)])]), v(1)],
                vec![call(0, vec![rc(merid, vec![rv(0)]), rc(suc, vec![rv(1)])])],
            ),
            clause(
                1,
                vec![c(north, vec![]), c(suc, vec![v(0)])],
                vec![call(1, vec![rc(north, vec![]), rv(0)])],
            ),
        ],
    );
    let (st, mut pooled) = beneath_a_split_of_column_1(&mut p, &f);
    pooled.own = vec![CallId(1)];
    let alive: Vec<Alive<M>> = (at_the_root(&st, &f).into_iter())
        .filter(|a| a.clause.0 == 1)
        .collect();
    let n = key(&st, 0);
    let Ok(Placed::Ind(at)) = place(&mut p.m, &f, &st, Some(n), &alive, &pooled) else {
        panic!("ind n in north")
    };
    assert_eq!(calls_of(&at.serves), vec![1]);
}

#[test]
fn a_pooled_call_at_a_constructor_of_another_data_type_is_not_read() {
    // f north (suc n) = f north n ; f south (cons m a l) = f south l.
    // y's type is given as it stands in north's case, ℕ; south's clause writes `cons` at y's place.
    let mut p = Prelude::new();
    let (ty_x, north, south, _) = three_cases(&mut p);
    let (nat, suc, cons) = (p.nat, p.suc, p.cons);
    let ty = pi(
        &mut p,
        vec![
            ("x", Box::new(move |_, _| ty_x)),
            ("y", Box::new(move |_, _| nat)),
        ],
        nat,
    );
    let f = function(
        ty,
        vec![E; 2],
        vec![
            clause(
                0,
                vec![c(north, vec![]), c(suc, vec![v(0)])],
                vec![call(0, vec![rc(north, vec![]), rv(0)])],
            ),
            clause(
                1,
                vec![c(south, vec![]), c(cons, vec![v(0), v(1), v(2)])],
                vec![call(1, vec![rc(south, vec![]), rv(2)])],
            ),
        ],
    );
    let (st, mut pooled) = beneath_a_split_of_column_1(&mut p, &f);
    pooled.own = vec![CallId(0)];
    let alive: Vec<Alive<M>> = (at_the_root(&st, &f).into_iter())
        .filter(|a| a.clause.0 == 0)
        .collect();
    let y = key(&st, 0);
    let Ok(Placed::Ind(at)) = place(&mut p.m, &f, &st, Some(y), &alive, &pooled) else {
        panic!("ind y in north")
    };
    assert_eq!(calls_of(&at.serves), vec![0]);
}

/// `T b`, with `T zero = ℕ ; T (suc _) = ℕ`: an eliminator on b.
fn t_at(p: &mut Prelude, b: Val) -> Val {
    let (x, _) = p.m.generic("x", p.nat);
    let universe = p.m.quote(p.type0).unwrap_or_else(|_| panic!("a stop"));
    let head = crate::sem::ElimHead {
        sort: p.nat_sort,
        levels: Vec::new(),
        motive_level: 1,
        ps: Vec::new(),
        motive: p.m.lam(x, universe),
        siblings: Vec::new(),
    };
    let nat = p.m.quote(p.nat).unwrap_or_else(|_| panic!("a stop"));
    let (k, _) = p.m.generic("k", p.nat);
    let (h, _) = p.m.generic("h", p.type0);
    let at_suc = p.m.lam(h, nat.clone());
    let at_suc = p.m.lam(k, at_suc);
    let scrutinee = p.m.quote(b).unwrap_or_else(|_| panic!("a stop"));
    let term = p.m.elim(&head, vec![nat, at_suc], Vec::new(), scrutinee);
    p.m.eval(&term).unwrap_or_else(|_| panic!("a stop"))
}

#[test]
fn a_candidate_whose_type_has_no_head_form_is_refused() {
    // 11.3, 3.  f : (b : ℕ) → T b → ℕ ; f zero zero = … ; f zero (suc n) = f zero n ; f (suc b) y = …
    // At the root N splits b; y is a candidate by the call, and `T b` has no head form.
    let mut p = Prelude::new();
    let (nat, zero, suc) = (p.nat, p.zero, p.suc);
    let ty = pi(
        &mut p,
        vec![
            ("b", Box::new(move |_, _| nat)),
            ("y", Box::new(move |p, xs| t_at(p, xs[0]))),
        ],
        nat,
    );
    let f = function(
        ty,
        vec![E; 2],
        vec![
            clause(0, vec![c(zero, vec![]), c(zero, vec![])], vec![]),
            clause(
                1,
                vec![c(zero, vec![]), c(suc, vec![v(0)])],
                vec![call(0, vec![rc(zero, vec![]), rv(0)])],
            ),
            clause(2, vec![c(suc, vec![v(0)]), v(1)], vec![]),
        ],
    );
    let st = root(&mut p, &f);
    let (b, y) = (key(&st, 0), key(&st, 1));
    let alive = at_the_root(&st, &f);
    let Err(Ended::Refused(failed)) = place(&mut p.m, &f, &st, Some(b), &alive, &all(&f)) else {
        panic!("11.3, 3")
    };
    assert!(matches!(
        failed.into_parts().0,
        Why::NotData { x: Some(x), .. } if x.var == y
    ));
}

#[test]
fn a_pooled_call_at_an_overloaded_name_is_not_read_where_by_ys_type_it_does_neither() {
    // L = nil | cons A (L A) ; M = nil | cons (M A) A, the names overloaded.
    // f north (cons a l) = f north l ; f south (cons l a) = f south l.
    // y's type is given as it stands in north's case: y : L.
    // South's clause writes `cons`, which may be L's; by L's declaration its call, at the first
    // field, does neither. Read so, it would bar y in north.
    let mut p = Prelude::new();
    let (ty_x, north, south, _) = three_cases(&mut p);
    let nat = p.nat;
    let l = p.m.declare_data("L", 0, vec![], vec![]);
    let l_ty = p.m.data_value(l, vec![], vec![]);
    let (a, _) = p.m.generic("a", nat);
    let (t, _) = p.m.generic("t", l_ty);
    let cons_l =
        p.m.declare_con(l, "cons", vec![(a, false), (t, false)], vec![]);
    let m_sort = p.m.declare_data("M", 0, vec![], vec![]);
    let m_ty = p.m.data_value(m_sort, vec![], vec![]);
    let (t, _) = p.m.generic("t", m_ty);
    let (a, _) = p.m.generic("a", nat);
    let cons_m =
        p.m.declare_con(m_sort, "cons", vec![(t, false), (a, false)], vec![]);
    let overloaded = |fields: Vec<Pat<M>>| Pat::Con {
        cons: vec![cons_l, cons_m],
        explicit: fields.into(),
        named: Vec::new().into(),
        at: Span(0),
    };
    let ty = pi(
        &mut p,
        vec![
            ("x", Box::new(move |_, _| ty_x)),
            ("y", Box::new(move |_, _| l_ty)),
        ],
        nat,
    );
    let f = function(
        ty,
        vec![E; 2],
        vec![
            clause(
                0,
                vec![c(north, vec![]), overloaded(vec![v(0), v(1)])],
                vec![call(0, vec![rc(north, vec![]), rv(1)])],
            ),
            clause(
                1,
                vec![c(south, vec![]), overloaded(vec![v(0), v(1)])],
                vec![call(1, vec![rc(south, vec![]), rv(0)])],
            ),
        ],
    );
    let (st, mut pooled) = beneath_a_split_of_column_1(&mut p, &f);
    pooled.own = vec![CallId(0)];
    let alive: Vec<Alive<M>> = (at_the_root(&st, &f).into_iter())
        .filter(|a| a.clause.0 == 0)
        .collect();
    let y = key(&st, 0);
    let Ok(Placed::Ind(at)) = place(&mut p.m, &f, &st, Some(y), &alive, &pooled) else {
        panic!("ind y in north")
    };
    assert_eq!(calls_of(&at.serves), vec![0]);
}

// ---- 11.1, 11.2

#[test]
fn a_blank_inside_a_constructor_is_whatever_the_pattern_writes_there() {
    // f (cons m a (cons k b u)) = f (cons _ b u) : descends ; = f (cons _ _ _) : repeats
    let mut p = Prelude::new();
    let (cons, nat) = (p.cons, p.nat);
    let (_, a) = p.m.outer("A", p.type0);
    let (_, n) = p.m.outer("n", nat);
    let ty = pi(
        &mut p,
        vec![("v", Box::new(move |p, _| p.vec_ty(a, n)))],
        nat,
    );
    let pattern = || c(cons, vec![v(0), v(1), c(cons, vec![v(2), v(3), v(4)])]);
    let blank = || CallArg::Blank;
    let f = function(
        ty,
        vec![E],
        vec![clause(
            0,
            vec![pattern()],
            vec![
                call(0, vec![rc(cons, vec![blank(), rv(3), rv(4)])]),
                call(1, vec![rc(cons, vec![blank(), blank(), blank()])]),
                call(2, vec![rc(cons, vec![rv(2), rv(3), rv(4)])]),
            ],
        )],
    );
    let st = root(&mut p, &f);
    let does = |p: &mut Prelude, id: u32| {
        let (why, ..) = left_at_a_leaf(&mut p.m, &f, &st, &only(&[id])).into_parts();
        let Why::NotStructural { columns, .. } = why else {
            panic!("11.3, 6: a call left at a leaf is not structural")
        };
        columns[0].does
    };
    assert_eq!(does(&mut p, 0), Descent::Descends);
    assert_eq!(does(&mut p, 1), Descent::Repeats);
    assert_eq!(does(&mut p, 2), Descent::Descends);
}

#[test]
fn an_overloaded_name_is_picked_by_the_type_and_an_implicit_field_goes_by_its_name() {
    // T : Type ; leaf : T ; node : {l : T} (k : ℕ) (r : T) → T.   f (node {l = x} k r) = f x + f r
    let mut p = Prelude::new();
    let t = p.m.declare_data("T", 0, vec![], vec![]);
    let t_ty = p.m.data_value(t, vec![], vec![]);
    p.m.declare_con(t, "leaf", vec![], vec![]);
    let (l, _) = p.m.generic("l", t_ty);
    let (k, _) = p.m.generic("k", p.nat);
    let (r, _) = p.m.generic("r", t_ty);
    let node =
        p.m.declare_con(t, "node", vec![(l, true), (k, false), (r, false)], vec![]);
    let nat = p.nat;
    let ty = pi(&mut p, vec![("t", Box::new(move |_, _| t_ty))], nat);
    let pattern = Pat::Con {
        // `suc` stands for another type's constructor of the same name
        cons: vec![p.suc, node],
        explicit: vec![v(1), v(2)].into(),
        named: vec![Named {
            positions: vec![None, Some(0)],
            name_at: Span(0),
            after: 0,
            passed_over: false,
            pat: v(0),
        }]
        .into(),
        at: Span(0),
    };
    let f = function(
        ty,
        vec![E],
        vec![clause(
            0,
            vec![pattern],
            vec![call(0, vec![rv(0)]), call(1, vec![rv(2)])],
        )],
    );
    let st = root(&mut p, &f);
    let Ok(Placed::Ind(at)) = placed(&mut p, &f, &st, 0, &all(&f)) else {
        panic!("ind t")
    };
    assert_eq!(steps_of(&at.serves[0]), vec![(node, 0, 0)]);
    assert_eq!(steps_of(&at.serves[1]), vec![(node, 2, 1)]);
}

#[test]
fn with_no_call_nothing_is_placed() {
    let mut p = Prelude::new();
    let f = n2l(&mut p);
    let st = root(&mut p, &f);
    assert!(matches!(
        placed(&mut p, &f, &st, 1, &only(&[])),
        Ok(Placed::Nothing)
    ));
}

#[test]
fn an_implicit_that_the_call_leaves_out_matches_whether_or_not_the_pattern_names_it() {
    // V (A : Type 0) : ℕ → Type 0 ; vcons : {n : ℕ} → A → V A n → V A (suc n)
    // f (vcons a (vcons b u)) = f (vcons b u)   and   f (vcons a (vcons {m} b u)) = f (vcons b u)
    let mut p = Prelude::new();
    let (param, param_value) = p.m.generic("A", p.type0);
    let (index, _) = p.m.generic("i", p.nat);
    let vec = p.m.declare_data("V", 0, vec![param], vec![index]);
    let (n, n_value) = p.m.generic("n", p.nat);
    let (x, _) = p.m.generic("x", param_value);
    let tail = p.m.data_value(vec, vec![param_value], vec![n_value]);
    let (xs, _) = p.m.generic("xs", tail);
    let suc_n = p.suc_value(n_value);
    let fields = vec![(n, true), (x, false), (xs, false)];
    let vcons = p.m.declare_con(vec, "vcons", fields, vec![suc_n]);
    let (_, a_ty) = p.m.outer("A", p.type0);
    let (_, k) = p.m.outer("k", p.nat);
    let nat = p.nat;
    let ty = pi(
        &mut p,
        vec![(
            "v",
            Box::new(move |p, _| p.m.data_value(vec, vec![a_ty], vec![k])),
        )],
        nat,
    );
    for named in [false, true] {
        let named = if named {
            vec![Named {
                positions: vec![Some(0)],
                name_at: Span(0),
                after: 0,
                passed_over: false,
                pat: v(9),
            }]
        } else {
            Vec::new()
        };
        let inner = Pat::Con {
            cons: vec![vcons],
            explicit: vec![v(1), v(2)].into(),
            named: named.into(),
            at: Span(0),
        };
        let f = function(
            ty,
            vec![E],
            vec![clause(
                0,
                vec![c(vcons, vec![v(0), inner])],
                vec![call(0, vec![rc(vcons, vec![rv(1), rv(2)])])],
            )],
        );
        let st = root(&mut p, &f);
        let Ok(Placed::Ind(at)) = placed(&mut p, &f, &st, 0, &all(&f)) else {
            panic!("ind v")
        };
        assert_eq!(steps_of(&at.serves[0]), vec![(vcons, 2, 0)]);
    }
}

// ---- 11.5's premises 2 and 3

#[test]
fn an_entry_at_a_pretype_in_the_reach_is_refused() {
    // f : (n : ℕ) (e : Pre) (y : Fin n) → ℕ ; the index names n, so e stands from e₀ to y
    let mut p = Prelude::new();
    let nat = p.nat;
    let f = on_fin(
        &mut p,
        vec![
            ("n", Box::new(move |_, _| nat)),
            ("e", Box::new(|p, _| p.m.pretype())),
        ],
        Box::new(|_, xs| xs[0]),
    );
    let st = root(&mut p, &f);
    let Err(Why::ReachNotMovable { entry, .. }) = placed(&mut p, &f, &st, 2, &all(&f)) else {
        panic!("11.5, 2")
    };
    assert!(entry.var == key(&st, 1));
}

#[test]
fn an_entry_after_y_that_stays_and_is_typed_over_the_reach_is_refused() {
    // f : (n : ℕ) (y : Fin n) (e : Fin n → Pre) → ℕ ;  f n (fs k i) e = f _ i …
    let mut p = Prelude::new();
    let (nat, fin, fs) = (p.nat, p.fin, p.fs);
    let ty = pi(
        &mut p,
        vec![
            ("n", Box::new(move |_, _| nat)),
            (
                "y",
                Box::new(move |p, xs| p.m.data_value(fin, vec![], vec![xs[0]])),
            ),
            (
                "e",
                Box::new(move |p, xs| {
                    let (dom, cod) = (p.m.data_value(fin, vec![], vec![xs[0]]), p.m.pretype());
                    p.m.arrow(dom, cod)
