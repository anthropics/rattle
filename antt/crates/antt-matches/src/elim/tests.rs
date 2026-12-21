// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Section 12 on the model: the three forms, a named hypothesis in each, and what is refused.

use std::rc::Rc;

use super::{LocalForm, local};
use crate::judge;
use crate::model::prelude::Prelude;
use crate::model::{ConId, M, Model, Span, Term, Val};
use crate::rec::serve;
use crate::sem::{Ask, Leaf, Sem, Typed};
use crate::text::{
    Body, Call, CallArg, CallId, Clause, ClauseId, Function, FunctionId, Pat, PatVar, Plicity,
};
use crate::why::{Ended, Why};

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

/// `(r → h)`
fn with(field: Pat<M>, h: Option<u32>) -> Pat<M> {
    Pat::WithHypothesis {
        field: Rc::new(field),
        hypothesis: h.map(PatVar),
        at: Span(50),
    }
}

fn case(id: u32, pattern: Pat<M>, calls: Vec<Call<M>>) -> Clause<M> {
    Clause {
        id: ClauseId(id),
        at: Span(0),
        explicit: vec![pattern],
        named: Vec::new(),
        body: Body::Term,
        calls,
    }
}

fn cases(p: &Prelude, clauses: Vec<Clause<M>>) -> Function<M> {
    Function {
        id: FunctionId(0),
        at: Span(0),
        // No form of a local `elim` reads the function's own type; the goal comes with the form
        // (12.1 to 12.3).
        ty: p.nat,
        binders: vec![Plicity::Explicit],
        explicit: 1,
        clauses,
    }
}

fn typed(value: Val, ty: Val) -> Typed<Val> {
    Typed { value, ty }
}

fn name(leaf: &Leaf<M>, n: u32) -> Typed<Val> {
    let row = leaf
        .names
        .iter()
        .find(|row| row.name == PatVar(n))
        .expect("the case binds the name");
    typed(row.value, row.ty.expect("no dimension"))
}

fn ok<R>(answer: Ask<R>) -> R {
    answer.unwrap_or_else(|_| panic!("a judgment stopped"))
}

fn made(p: &mut Prelude, form: LocalForm<Val>, f: &Function<M>) -> Result<Rc<Term>, Why<M>> {
    match local(&mut p.m, form, f) {
        Ok(tm) => {
            assert!(
                p.m.unbound(&tm).is_empty(),
                "an emitted term names a binder that nothing above it binds"
            );
            Ok(tm)
        }
        Err(Ended::Refused(failed)) => Err(failed.into_parts().0),
        Err(Ended::Stopped(_)) => panic!("a judgment stopped"),
    }
}

fn body(p: &mut Prelude, id: u32, f: impl Fn(&mut Model, &Leaf<M>) -> Ask<Rc<Term>> + 'static) {
    p.m.bodies.push((ClauseId(id), Rc::new(f)));
}

fn converts(p: &mut Prelude, a: Val, b: Val, ty: Val) -> bool {
    ok(judge::converts(&mut p.m, a, b, ty)).is_ok()
}

/// Γ⁺ = a : ℕ , s : ℕ → ℕ → ℕ, and the two cases `zero ↦ a | suc (m → h) ↦ s m h`, h being read by
/// `hypothesis`.
fn fold(
    p: &mut Prelude,
    calls: Vec<Call<M>>,
    hypothesis: impl Fn(&mut Model, &Leaf<M>) -> Ask<Rc<Term>> + 'static,
) -> (Function<M>, Val, Val) {
    let nat = p.nat;
    let (_, a) = p.m.outer("a", nat);
    let to_nat = p.m.arrow(nat, nat);
    let binary = p.m.arrow(nat, to_nat);
    let (_, step) = p.m.outer("s", binary);
    body(p, 0, move |m, _| m.quote(a));
    body(p, 1, move |m, leaf| {
        let (f, x) = (m.quote(step)?, m.quote(name(leaf, 0).value)?);
        let h = hypothesis(m, leaf)?;
        Ok(Sem::app(m, f, vec![x, h]))
    });
    let f = cases(
        p,
        vec![
            case(0, c(p.zero, vec![]), vec![]),
            case(1, c(p.suc, vec![with(v(0), Some(1))]), calls),
        ],
    );
    (f, a, step)
}

/// `fold zero ≡ a` and `fold (suc k) ≡ s k (fold k)`.
fn computes_as_the_fold(
    p: &mut Prelude,
    fold: impl Fn(&mut Prelude, Val) -> Val,
    a: Val,
    step: Val,
) {
    let nat = p.nat;
    let (_, k) = p.m.outer("k", nat);
    let (zero, suc_k) = (p.zero_value(), p.suc_value(k));
    let at_zero = fold(p, zero);
    assert!(converts(p, at_zero, a, nat));
    let (at_suc, at_k) = (fold(p, suc_k), fold(p, k));
    let step_k = ok(p.m.apply(step, k));
    let right = ok(p.m.apply(step_k, at_k));
    assert!(converts(p, at_suc, right, nat));
}

// ---- 12.1

fn constant_motive(p: &mut Prelude) -> Typed<Val> {
    let (x, _) = p.m.generic("_", p.nat);
    let motive = p.m.lam_value(x, p.nat);
    let ty = p.m.arrow(p.nat, p.type0);
    typed(motive, ty)
}

#[test]
fn a_written_motive_gives_the_kernels_methods_and_its_hypothesis() {
    let mut p = Prelude::new();
    let (f, a, step) = fold(&mut p, vec![], |m, leaf| m.quote(name(leaf, 1).value));
    let (e, e_value) = p.m.outer("e", p.nat);
    let motive = constant_motive(&mut p);
    let form = LocalForm::Motive {
        scrutinee: typed(e_value, p.nat),
        motive,
        others: Vec::new(),
    };
    let Ok(tm) = made(&mut p, form, &f) else {
        panic!("12.1 should admit both cases under the written motive")
    };
    assert_eq!(
        p.m.show_term(&tm),
        "(elim_ℕ (λ _. ℕ) a (λ n. (λ n'. (s n n'))) e)"
    );
    let value = ok(p.m.eval(&tm));
    let at = move |p: &mut Prelude, x: Val| ok(p.m.instance(value, &[(e, x)]));
    computes_as_the_fold(&mut p, at, a, step);
}

/// 9.7, 12.4; 20.6: a leaf says of each name whether it is a pattern's variable or a hypothesis that the case names, under a written motive, where the name is the kernel's
/// hypothesis, and with none, where it is a call.
#[test]
fn a_leaf_tells_a_hypothesiss_name_from_a_patterns_variable() {
    for motive in [true, false] {
        let mut p = Prelude::new();
        let told = Rc::new(std::cell::RefCell::new(Vec::new()));
        let seen = told.clone();
        let calls = if motive {
            vec![]
        } else {
            vec![the_name_as_a_call()]
        };
        let (f, ..) = fold(&mut p, calls, move |m, leaf| {
            seen.borrow_mut()
                .extend(leaf.names.iter().map(|n| (n.name.0, n.hypothesis)));
            m.quote(name(leaf, 1).value)
        });
        let form = match motive {
            true => {
                let (_, e) = p.m.outer("e", p.nat);
                LocalForm::Motive {
                    scrutinee: typed(e, p.nat),
                    motive: constant_motive(&mut p),
                    others: Vec::new(),
                }
            }
            false => LocalForm::Lambda {
                expected: Some(p.m.arrow(p.nat, p.nat)),
            },
        };
        assert!(made(&mut p, form, &f).is_ok());
        assert_eq!(
            *told.borrow(),
            vec![(0, false), (1, true)],
            "motive: {motive}"
        );
    }
}

#[test]
fn under_a_written_motive_no_case_can_be_left_out() {
    let mut p = Prelude::new();
    let f = cases(&p, vec![case(0, c(p.zero, vec![]), vec![])]);
    let (_, e) = p.m.outer("e", p.nat);
    let motive = constant_motive(&mut p);
    let form = LocalForm::Motive {
        scrutinee: typed(e, p.nat),
        motive,
        others: Vec::new(),
    };
    let Err(Why::CaseLeftOut { left_out, .. }) = made(&mut p, form, &f) else {
        panic!("12.1 should refuse the form for the case of suc left out")
    };
    assert_eq!(left_out, vec![p.suc]);
}

#[test]
fn a_nested_pattern_under_a_written_motive_is_a_split_of_the_cases_own_field() {
    // elim e as (λ _. ℕ) [ zero ↦ a | suc zero ↦ a | suc (suc k) ↦ k ]
    let mut p = Prelude::new();
    let nat = p.nat;
    let (_, a) = p.m.outer("a", nat);
    for id in [0, 1] {
        body(&mut p, id, move |m, _| m.quote(a));
    }
    body(&mut p, 2, |m, leaf| m.quote(name(leaf, 0).value));
    let f = cases(
        &p,
        vec![
            case(0, c(p.zero, vec![]), vec![]),
            case(1, c(p.suc, vec![c(p.zero, vec![])]), vec![]),
            case(2, c(p.suc, vec![c(p.suc, vec![v(0)])]), vec![]),
        ],
    );
    let (e, e_value) = p.m.outer("e", nat);
    let motive = constant_motive(&mut p);
    let form = LocalForm::Motive {
        scrutinee: typed(e_value, nat),
        motive,
        others: Vec::new(),
    };
    let Ok(tm) = made(&mut p, form, &f) else {
        panic!("12.1 and 12.5 should admit a nested pattern under a written motive")
    };
    let value = ok(p.m.eval(&tm));
    let (_, k) = p.m.outer("k", nat);
    let suc_k = p.suc_value(k);
    let two = p.suc_value(suc_k);
    let at_two = ok(p.m.instance(value, &[(e, two)]));
    assert!(converts(&mut p, at_two, k, nat));
}

#[test]
fn under_a_written_motive_a_name_may_stand_on_a_field_whose_pattern_is_a_constructors() {
    // elim e as (λ _. ℕ) [ zero ↦ a | suc (zero → h) ↦ h | suc ((suc k) → h) ↦ h ]: h is the kernel's hypothesis (12.4),
    // whatever the field's own pattern is.
    let mut p = Prelude::new();
    let nat = p.nat;
    let (_, a) = p.m.outer("a", nat);
    body(&mut p, 0, move |m, _| m.quote(a));
    body(&mut p, 1, |m, leaf| m.quote(name(leaf, 0).value));
    body(&mut p, 2, |m, leaf| m.quote(name(leaf, 1).value));
    let (at_zero, at_suc) = (c(p.zero, vec![]), c(p.suc, vec![v(0)]));
    let f = cases(
        &p,
        vec![
            case(0, c(p.zero, vec![]), vec![]),
            case(1, c(p.suc, vec![with(at_zero, Some(0))]), vec![]),
            case(2, c(p.suc, vec![with(at_suc, Some(1))]), vec![]),
        ],
    );
    let (e, e_value) = p.m.outer("e", nat);
    let motive = constant_motive(&mut p);
    let form = LocalForm::Motive {
        scrutinee: typed(e_value, nat),
        motive,
        others: Vec::new(),
    };
    let Ok(tm) = made(&mut p, form, &f) else {
        panic!("12.4 should admit the name under a written motive")
    };
    // at suc (suc zero) the form is its own value at suc zero, which is its value at zero: a
    let value = ok(p.m.eval(&tm));
    let zero = p.zero_value();
    let one = p.suc_value(zero);
    let two = p.suc_value(one);
    let at_two = ok(p.m.instance(value, &[(e, two)]));
    assert!(converts(&mut p, at_two, a, nat));
}

#[test]
fn a_case_under_a_written_motive_is_held_to_its_constructors_declaration() {
    // suc ; suc m k ; suc {‹unknown› = k} m
    let mut p = Prelude::new();
    let (_, e) = p.m.outer("e", p.nat);
    for fields in [vec![], vec![v(0), v(1)]] {
        let found = fields.len() as u32;
        let f = cases(
            &p,
            vec![
                case(0, c(p.zero, vec![]), vec![]),
                case(1, c(p.suc, fields), vec![]),
            ],
        );
        let motive = constant_motive(&mut p);
        let form = LocalForm::Motive {
            scrutinee: typed(e, p.nat),
            motive,
            others: Vec::new(),
        };
        assert!(matches!(
            made(&mut p, form, &f),
            Err(Why::ConstructorArity { found: n, fields: 1, .. }) if n == found
        ));
    }
    let no_such_field = Pat::Con {
        cons: vec![p.suc],
        explicit: vec![v(0)].into(),
        named: vec![crate::text::Named {
            positions: vec![None],
            name_at: Span(7),
            after: 0,
            passed_over: false,
            pat: v(1),
        }]
        .into(),
        at: Span(0),
    };
    let f = cases(
        &p,
        vec![
            case(0, c(p.zero, vec![]), vec![]),
            case(1, no_such_field, vec![]),
        ],
    );
    let motive = constant_motive(&mut p);
    let form = LocalForm::Motive {
        scrutinee: typed(e, p.nat),
        motive,
        others: Vec::new(),
    };
    assert!(matches!(
        made(&mut p, form, &f),
        Err(Why::NoSuchField { name: Span(7), .. })
    ));
}

/// Tree = node ℕ Forest ; Forest = fnil | fcons Tree Forest, one `mutual` signature.
fn tree_and_forest(p: &mut Prelude) -> ([Val; 2], [ConId; 3]) {
    let tree = p.m.declare_data("Tree", 0, vec![], vec![]);
    let forest = p.m.declare_data("Forest", 0, vec![], vec![]);
    p.m.declare_together(&[tree, forest]);
    let (tree_ty, forest_ty) = (
        p.m.data_value(tree, vec![], vec![]),
        p.m.data_value(forest, vec![], vec![]),
    );
    let (n, _) = p.m.generic("n", p.nat);
    let (f, _) = p.m.generic("f", forest_ty);
    let node =
        p.m.declare_con(tree, "node", vec![(n, false), (f, false)], vec![]);
    let fnil = p.m.declare_con(forest, "fnil", vec![], vec![]);
    let (t, _) = p.m.generic("t", tree_ty);
    let (f, _) = p.m.generic("f", forest_ty);
    let fcons =
        p.m.declare_con(forest, "fcons", vec![(t, false), (f, false)], vec![]);
    ([tree_ty, forest_ty], [node, fnil, fcons])
}

fn into_nat(p: &mut Prelude, from: Val) -> Typed<Val> {
    let (x, _) = p.m.generic("_", from);
    let motive = p.m.lam_value(x, p.nat);
    let ty = p.m.arrow(from, p.type0);
    typed(motive, ty)
}

#[test]
fn at_a_mutual_family_a_motive_for_each_type_has_a_case_for_each_constructor_of_each() {
    // elim e as (λ _. ℕ) (λ _. ℕ) [ node n (f → hf) ↦ suc hf | fnil ↦ zero | fcons (t → ht) (f → hf) ↦ s ht hf ]
    let mut p = Prelude::new();
    let ([tree_ty, forest_ty], [node, fnil, fcons]) = tree_and_forest(&mut p);
    let (nat, zero, suc) = (p.nat, p.zero, p.suc);
    let to_nat = p.m.arrow(nat, nat);
    let binary = p.m.arrow(nat, to_nat);
    let (_, step) = p.m.outer("s", binary);
    body(&mut p, 0, move |m, leaf| {
        let hf = m.quote(name(leaf, 2).value)?;
        Ok(m.con_tm(suc, &[], vec![], vec![hf]))
    });
    body(&mut p, 1, move |m, _| {
        Ok(m.con_tm(zero, &[], vec![], vec![]))
    });
    body(&mut p, 2, move |m, leaf| {
        let (f, ht, hf) = (
            m.quote(step)?,
            m.quote(name(leaf, 1).value)?,
            m.quote(name(leaf, 3).value)?,
        );
        Ok(Sem::app(m, f, vec![ht, hf]))
    });
    let all = vec![
        case(0, c(node, vec![v(0), with(v(1), Some(2))]), vec![]),
        case(1, c(fnil, vec![]), vec![]),
        case(
            2,
            c(fcons, vec![with(v(0), Some(1)), with(v(2), Some(3))]),
            vec![],
        ),
    ];
    let (e, e_value) = p.m.outer("e", tree_ty);
    let form = |p: &mut Prelude| LocalForm::Motive {
        scrutinee: typed(e_value, tree_ty),
        motive: into_nat(p, tree_ty),
        others: vec![into_nat(p, forest_ty)],
    };
    let f = cases(&p, all.clone());
    let at_both = form(&mut p);
    let Ok(tm) = made(&mut p, at_both, &f) else {
        panic!("12.1 should admit a case for each constructor of both types")
    };
    // total (node n (fcons t fnil)) ≡ suc (s (total t) zero)
    let value = ok(p.m.eval(&tm));
    let (_, n) = p.m.outer("n", nat);
    let (_, t) = p.m.outer("t", tree_ty);
    let nil = p.m.con_value(fnil, vec![]);
    let one = p.m.con_value(fcons, vec![t, nil]);
    let whole = p.m.con_value(node, vec![n, one]);
    let (left, at_t) = (
        ok(p.m.instance(value, &[(e, whole)])),
        ok(p.m.instance(value, &[(e, t)])),
    );
    let step_t = ok(p.m.apply(step, at_t));
    let z = p.zero_value();
    let inner = ok(p.m.apply(step_t, z));
    let right = p.suc_value(inner);
    assert!(converts(&mut p, left, right, nat));

    // a case of the other type left out
    let f = cases(&p, all[..2].to_vec());
    let at_both = form(&mut p);
    let Err(Why::CaseLeftOut { left_out, .. }) = made(&mut p, at_both, &f) else {
        panic!("12.1 should refuse the form for the case of fcons left out")
    };
    assert_eq!(left_out, vec![fcons]);
}

#[test]
fn at_a_mutual_family_one_motive_has_the_cases_of_the_scrutinees_type_alone() {
    // elim e as (λ _. ℕ) [ node n f ↦ n ] ; a case of Forest's is a foreign one
    let mut p = Prelude::new();
    let ([tree_ty, _], [node, fnil, _]) = tree_and_forest(&mut p);
    let nat = p.nat;
    body(&mut p, 0, |m, leaf| m.quote(name(leaf, 0).value));
    let (e, e_value) = p.m.outer("e", tree_ty);
    let form = |p: &mut Prelude| LocalForm::Motive {
        scrutinee: typed(e_value, tree_ty),
        motive: into_nat(p, tree_ty),
        others: Vec::new(),
    };
    let f = cases(&p, vec![case(0, c(node, vec![v(0), v(1)]), vec![])]);
    let one = form(&mut p);
    let Ok(tm) = made(&mut p, one, &f) else {
        panic!("12.1 should admit the cases of Tree alone under one motive")
    };
    let value = ok(p.m.eval(&tm));
    let (_, n) = p.m.outer("n", nat);
    let nil = p.m.con_value(fnil, vec![]);
    let whole = p.m.con_value(node, vec![n, nil]);
    let left = ok(p.m.instance(value, &[(e, whole)]));
    assert!(converts(&mut p, left, n, nat));

    let f = cases(
        &p,
        vec![
            case(0, c(node, vec![v(0), v(1)]), vec![]),
            case(1, c(fnil, vec![]), vec![]),
        ],
    );
    let one = form(&mut p);
    assert!(matches!(
        made(&mut p, one, &f),
        Err(Why::WrongConstructor { .. })
    ));

    // node n (f → h): a name on a field of the other sort, at which nothing is computed (12.4)
    let f = cases(
        &p,
        vec![case(0, c(node, vec![v(0), with(v(1), Some(2))]), vec![])],
    );
    let one = form(&mut p);
    assert!(matches!(
        made(&mut p, one, &f),
        Err(Why::HypothesisWhereNoMotiveIsWritten {
            named: PatVar(2),
            ..
        })
    ));
}

#[test]
fn under_a_written_motive_too_implicit_fields_are_named_in_the_types_order() {
    // e : {n : ℕ} → ℕ → {m : ℕ} → E
    let mut p = Prelude::new();
    let sort = p.m.declare_data("E", 0, vec![], vec![]);
    let ty = p.m.data_value(sort, vec![], vec![]);
    let fields = ["n", "k", "m"].map(|x| p.m.generic(x, p.nat).0);
    let e = p.m.declare_con(
        sort,
        "e",
        vec![(fields[0], true), (fields[1], false), (fields[2], true)],
        vec![],
    );
    let zero = p.zero;
    body(&mut p, 0, move |m, _| {
        Ok(m.con_tm(zero, &[], vec![], vec![]))
    });
    let (_, x) = p.m.outer("x", ty);
    let named = |position, after, var| crate::text::Named {
        positions: vec![Some(position)],
        name_at: Span(7),
        after,
        passed_over: false,
        pat: v(var),
    };
    for (names, wanted) in [
        // e {n = a} k {m = b} ; e k {m = b}
        (vec![named(0, 0, 1), named(2, 1, 2)], None),
        (vec![named(2, 1, 1)], None),
        // e k {n = a} ; e k {m = b} {n = a}: too late
        (vec![named(0, 1, 1)], Some(true)),
        (vec![named(2, 1, 1), named(0, 1, 2)], Some(true)),
        // e {m = b} k: m's field comes after the next explicit one
        (vec![named(2, 0, 1)], Some(false)),
    ] {
        let pattern = Pat::Con {
            cons: vec![e],
            explicit: vec![v(0)].into(),
            named: names.into(),
            at: Span(0),
        };
        let f = cases(&p, vec![case(0, pattern, vec![])]);
        let form = LocalForm::Motive {
            scrutinee: typed(x, ty),
            motive: into_nat(&mut p, ty),
            others: Vec::new(),
        };
        match (made(&mut p, form, &f), wanted) {
            (Ok(_), None) => {}
            (Err(Why::NamedOutOfOrder { too_late, name, .. }), Some(late)) => {
                assert_eq!((too_late, name), (late, Span(7)));
            }
            (said, _) => panic!(
                "4.6: {:?}, wanted {wanted:?}",
                said.map(|_| ()).map_err(|why| why.name())
            ),
        }
    }
}

// ---- 12.2, 12.3

/// The name h as the translation lists it: `self r`, a call that descends at x's place.
fn the_name_as_a_call() -> Call<M> {
    Call {
        id: CallId(0),
        at: Span(50),
        of: FunctionId(0),
        args: vec![CallArg::Variable(PatVar(0), 0)],
    }
}

fn served(m: &mut Model, leaf: &Leaf<M>) -> Ask<Rc<Term>> {
    let args = [name(leaf, 0)];
    match m
        .aside(|m| serve(m, &leaf.nodes, &the_name_as_a_call(), &args, &[]))
        .0?
    {
        Ok(tm) => Ok(tm),
        Err(_) => panic!("the name is refused"),
    }
}

#[test]
fn the_lambda_form_is_ind_where_a_case_names_a_hypothesis() {
    let mut p = Prelude::new();
    let (f, a, step) = fold(&mut p, vec![the_name_as_a_call()], served);
    let goal = p.m.arrow(p.nat, p.nat);
    let form = LocalForm::Lambda {
        expected: Some(goal),
    };
    let Ok(tm) = made(&mut p, form, &f) else {
        panic!("12.2 should admit the lambda form at ℕ → ℕ")
    };
    let value = ok(p.m.eval(&tm));
    let at = move |p: &mut Prelude, x: Val| ok(p.m.apply(value, x));
    computes_as_the_fold(&mut p, at, a, step);
}

#[test]
fn with_no_motive_the_form_is_the_lambda_form_at_the_scrutinee() {
    let mut p = Prelude::new();
    let (f, a, step) = fold(&mut p, vec![the_name_as_a_call()], served);
    let (e, e_value) = p.m.outer("e", p.nat);
    let form = LocalForm::NoMotive {
        scrutinee: typed(e_value, p.nat),
        expected: Some(p.nat),
    };
    let Ok(tm) = made(&mut p, form, &f) else {
        panic!("12.3 should admit the form with no motive at an expected type")
    };
    // (the model states `let x : ℕ = e in N[x]` by a β-redex)
    let shown = p.m.show_term(&tm);
    assert!(
        shown.starts_with("((λ x. ") && shown.ends_with(" e)"),
        "{shown}"
    );
    let value = ok(p.m.eval(&tm));
    let at = move |p: &mut Prelude, x: Val| ok(p.m.instance(value, &[(e, x)]));
    computes_as_the_fold(&mut p, at, a, step);
}

/// A case that names a hypothesis and whose whole body is `elim y [ ]` (4.8): an absurd split in a local form's tree. The
/// language's road asks nothing there that is made for a check of a clause: the model panics if it does.
#[test]
fn an_absurd_case_that_names_a_hypothesis_asks_nothing_of_a_check() {
    // T = t0 | t1 T ⊥ ; elim [ t0 ↦ zero | t1 (r → h) y ↦ elim y [ ] ] ⇐ T → ℕ, and at a scrutinee
    let mut p = Prelude::new();
    let sort = p.m.declare_data("T", 0, vec![], vec![]);
    let ty = p.m.data_value(sort, vec![], vec![]);
    let t0 = p.m.declare_con(sort, "t0", vec![], vec![]);
    let (r, _) = p.m.generic("r", ty);
    let (y, _) = p.m.generic("y", p.bottom);
    let t1 =
        p.m.declare_con(sort, "t1", vec![(r, false), (y, false)], vec![]);
    let zero = p.zero;
    body(&mut p, 0, move |m, _| {
        Ok(m.con_tm(zero, &[], vec![], vec![]))
    });
    let mut absurd = case(
        1,
