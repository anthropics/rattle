// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The lowering's and the split's tests, on the model. Each emitted form is compared with the rule's term
//! written out by hand, and each clause is then checked to hold by `refl` of the emitted term (section 13).
//!
//! How the model names a binder: a pattern variable `var(k)` gives `p100k`; a binder that is bound again,
//! or a motive's own copy, is its original with a prime; an equation is `q`, a coherence `α`, and what
//! nothing names is `x`.

use std::rc::Rc;

use crate::judge;
use crate::lower::carry::{self, Family};
use crate::model::prelude::Prelude;
use crate::model::{ConId, M, Model, Span, Term, Val, VarId};
use crate::sem::{Leaf, Sem, TypeHead, Typed, ValueHead};
use crate::text::{Body, Clause, ClauseId, Function, FunctionId, Pat, PatVar};
use crate::tree::compile;
use crate::why::Made;

fn ok<R>(answer: Result<R, crate::stop::Stop>) -> R {
    answer.unwrap_or_else(|_| panic!("the operation was expected to finish, but it stopped"))
}

fn made<R>(made: Made<Model, R>) -> R {
    made.unwrap_or_else(|ended| match ended {
        crate::why::Ended::Refused(failed) => {
            let why = failed.into_parts().0;
            panic!("expected to be made, but it was refused: {}", word(&why))
        }
        crate::why::Ended::Stopped(_) => panic!("expected to be made, but the work stopped"),
    })
}

// ---- the text

fn var(name: u32) -> Pat<M> {
    Pat::Variable {
        name: PatVar(name),
        at: Span(1000 + name),
    }
}

fn con(c: ConId, explicit: Vec<Pat<M>>) -> Pat<M> {
    Pat::Con {
        cons: vec![c],
        explicit: explicit.into(),
        named: Vec::new().into(),
        at: Span(50),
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

fn absurd(id: u32, explicit: Vec<Pat<M>>, y: u32) -> Clause<M> {
    Clause {
        body: Body::ElimOfNoCase(PatVar(y)),
        ..clause(id, explicit)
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

type Over<'a> = &'a dyn Fn(&mut Prelude, &[Val]) -> Val;

/// `(x₁ : A₁) … (xₙ : Aₙ) → C`, each type made from the values of the earlier binders.
fn pi(p: &mut Prelude, binders: Vec<(&str, Over)>, cod: Over) -> Val {
    let (mut vars, mut values) = (Vec::new(), Vec::new());
    for (name, ty) in binders {
        let ty = ty(p, &values);
        let (x, value) = p.m.generic(name, ty);
        vars.push(x);
        values.push(value);
    }
    let cod = cod(p, &values);
    vars.into_iter()
        .rev()
        .fold(cod, |cod, x| p.m.pi_value(x, cod))
}

fn nat(p: &mut Prelude, _: &[Val]) -> Val {
    p.nat
}

fn type0(p: &mut Prelude, _: &[Val]) -> Val {
    p.type0
}

fn apply(p: &mut Prelude, f: Val, args: &[Val]) -> Val {
    args.iter().fold(f, |f, a| ok(p.m.apply(f, *a)))
}

/// What a pattern variable stands for at a leaf.
fn named(leaf: &Leaf<M>, name: u32) -> Val {
    let found = leaf.names.iter().find(|n| n.name == PatVar(name));
    found.expect("the clause binds the name").value
}

/// Gives clause `id` the body `head names…`; with no head, the one name itself.
fn body(p: &mut Prelude, id: u32, head: Option<Val>, names: &'static [u32]) {
    let of = move |m: &mut Model, leaf: &Leaf<M>| {
        let mut args = Vec::new();
        for name in names {
            args.push(m.quote(named(leaf, *name))?);
        }
        Ok(match head {
            Some(head) => {
                let head = m.quote(head)?;
                Sem::app(m, head, args)
            }
            None => args.remove(0),
        })
    };
    p.m.bodies.push((ClauseId(id), Rc::new(of)));
}

/// `term args ≡ expected : ty`: the clause holds by `refl`.
fn holds(p: &mut Prelude, term: &Rc<Term>, args: &[Val], expected: Val, ty: Val) -> bool {
    let f = ok(p.m.eval(term));
    let value = apply(p, f, args);
    ok(judge::converts(&mut p.m, value, expected, ty)).is_ok()
}

// ---- 9.2

/// `Vec A`, as 9.2 sees it.
fn vec_family(p: &Prelude, a: Val) -> Family<M> {
    Family {
        sort: p.vec,
        levels: vec![],
        ps: vec![a],
        level: 0,
        index_levels: vec![0],
        rests_on: vec![vec![]],
    }
}

#[test]
fn one_index_is_carried_by_one_j() {
    // 9.2: x̂ = J I y (λ k _. X ps k) x' e q   (X/TR1-tail)
    let mut p = Prelude::new();
    let (_, a) = p.m.outer("A", p.type0);
    let (_, y) = p.m.outer("y", p.nat);
    let (_, m) = p.m.outer("m", p.nat);
    let vec_y = p.vec_ty(a, y);
    let (_, x) = p.m.outer("x'", vec_y);
    let suc_m = p.suc_value(m);
    let family = vec_family(&p, a);
    let eqs = ok(carry::equations(&mut p.m, &family, &[y], &[suc_m]));
    assert_eq!(eqs.len(), 1);
    assert_eq!(p.m.show(eqs[0].q.ty), "(Id ℕ y (suc m))");
    let along = [eqs[0].q.value];
    let hat = ok(carry::carried(&mut p.m, &family, x, &[y], &[suc_m], &along));
    assert_eq!(
        p.m.show(hat),
        "(J ℕ y (λ n. (λ q. (Vec A n))) x' (suc m) q)"
    );
}

#[test]
fn two_plain_indices_are_nested_the_first_equation_outermost() {
    // 9.2: x̂ = J I₁ y₁ (λ k _. X ps k e₂) (J I₂ y₂ (λ k _. X ps y₁ k) x' e₂ q₂) e₁ q₁
    let mut p = Prelude::new();
    let names = ["y₁", "y₂", "e₁", "e₂"];
    let [y1, y2, e1, e2] = names.map(|name| p.m.outer(name, p.nat).1);
    let le = p.m.data_value(p.le, vec![], vec![y1, y2]);
    let (_, x) = p.m.outer("x'", le);
    let family = Family {
        sort: p.le,
        levels: vec![],
        ps: vec![],
        level: 0,
        index_levels: vec![0, 0],
        rests_on: vec![vec![], vec![]],
    };
    let eqs = ok(carry::equations(&mut p.m, &family, &[y1, y2], &[e1, e2]));
    assert_eq!(p.m.show(eqs[0].q.ty), "(Id ℕ y₁ e₁)");
    assert_eq!(p.m.show(eqs[1].q.ty), "(Id ℕ y₂ e₂)");
    let along = [eqs[0].q.value, eqs[1].q.value];
    let hat = ok(carry::carried(
        &mut p.m,
        &family,
        x,
        &[y1, y2],
        &[e1, e2],
        &along,
    ));
    assert_eq!(
        p.m.show(hat),
        "(J ℕ y₁ (λ m. (λ q. (Le m e₂))) (J ℕ y₂ (λ n. (λ q. (Le y₁ n))) x' e₂ q) e₁ q)"
    );
}

#[test]
fn a_position_that_is_not_plain_is_carried_and_the_motive_takes_the_later_ones() {
    // X/TR8-dependent-index: data P : (n : ℕ) → Fin n → Type 0
    let mut p = Prelude::new();
    let (n, n_value) = p.m.generic("n", p.nat);
    let fin_n = p.m.data_value(p.fin, vec![], vec![n_value]);
    let (i, _) = p.m.generic("i", fin_n);
    let sort = p.m.declare_data("P", 0, vec![], vec![n, i]);
    let (_, y1) = p.m.outer("y₁", p.nat);
    let fin_y1 = p.m.data_value(p.fin, vec![], vec![y1]);
    let (_, y2) = p.m.outer("y₂", fin_y1);
    let (_, e1) = p.m.outer("e₁", p.nat);
    let fin_e1 = p.m.data_value(p.fin, vec![], vec![e1]);
    let (_, e2) = p.m.outer("e₂", fin_e1);
    let at_y = p.m.data_value(sort, vec![], vec![y1, y2]);
    let (_, x) = p.m.outer("x'", at_y);
    let family = Family {
        sort,
        levels: vec![],
        ps: vec![],
        level: 0,
        index_levels: vec![0, 0],
        rests_on: vec![vec![], vec![0]],
    };
    let eqs = ok(carry::equations(&mut p.m, &family, &[y1, y2], &[e1, e2]));
    assert_eq!(p.m.show(eqs[0].q.ty), "(Id ℕ y₁ e₁)");
    // q₂ : Id (Fin e₁) (J ℕ y₁ (λ k _. Fin k) y₂ e₁ q₁) e₂
    assert_eq!(
        p.m.show(eqs[1].q.ty),
        "(Id (Fin e₁) (J ℕ y₁ (λ n. (λ q. (Fin n))) y₂ e₁ q) e₂)"
    );
    let along = [eqs[0].q.value, eqs[1].q.value];
    let hat = ok(carry::carried(
        &mut p.m,
        &family,
        x,
        &[y1, y2],
        &[e1, e2],
        &along,
    ));
    // hat = J ℕ y₁ (λ a e. (z : Fin a) → Id (Fin a) (J ℕ y₁ (λ k _. Fin k) y₂ a e) z → P a z)
    //        (λ z ε. J (Fin y₁) y₂ (λ z' _. P y₁ z') x' z ε) e₁ q₁ e₂ q₂
    assert_eq!(
        p.m.show(hat),
        "(((J ℕ y₁ \
         (λ n. (λ q. ((i : (Fin n)) → ((q : (Id (Fin n) (J ℕ y₁ (λ n. (λ q. (Fin n))) y₂ n q) i)) → (P n i))))) \
         (λ i. (λ q. (J (Fin y₁) y₂ (λ i. (λ q. (P y₁ i))) x' i q))) e₁ q) e₂) q)"
    );
}

#[test]
fn a_position_is_carried_only_along_those_on_which_it_rests() {
    // data Q : (n : ℕ) → Fin n → Fin n → Type 0
    let mut p = Prelude::new();
    let three = |m: &mut Model, names: [&str; 3], outer: bool| {
        let made = |m: &mut Model, name, ty| match outer {
            true => m.outer(name, ty),
            false => m.generic(name, ty),
        };
        let n = made(m, names[0], p.nat);
        let fin = m.data_value(p.fin, vec![], vec![n.1]);
        [n, made(m, names[1], fin), made(m, names[2], fin)]
    };
    let declared = three(&mut p.m, ["n", "i", "j"], false).map(|x| x.0);
    let from = three(&mut p.m, ["y₁", "y₂", "y₃"], true).map(|x| x.1);
    let to = three(&mut p.m, ["e₁", "e₂", "e₃"], true).map(|x| x.1);
    let family = Family {
        sort: p.m.declare_data("Q", 0, vec![], declared.into()),
        levels: vec![],
        ps: vec![],
        level: 0,
        index_levels: vec![0, 0, 0],
        rests_on: crate::sem::rests_on(3, |_, j| j == 0),
    };
    let eqs = ok(carry::equations(&mut p.m, &family, &from, &to));
    assert_eq!(
        p.m.show(eqs[2].q.ty),
        "(Id (Fin e₁) (J ℕ y₁ (λ n. (λ q. (Fin n))) y₃ e₁ q) e₃)"
    );
}

#[test]
fn a_position_rests_on_what_those_that_it_names_rest_on() {
    let each_names_the_one_before = crate::sem::rests_on(4, |k, j| k < 3 && j + 1 == k);
    let wanted: [&[usize]; 4] = [&[], &[0], &[0, 1], &[]];
    assert_eq!(each_names_the_one_before, wanted);
}

// ---- whole functions

#[test]
fn keep() {
    // Section 9's worked example, whole (X/TR12-keep).
    let mut p = Prelude::new();
    let fin_n: Over = &|p, v| p.m.data_value(p.fin, vec![], vec![v[1]]);
    let vec_a_n: Over = &|p, v| p.vec_ty(v[0], v[1]);
    let binders = vec![
        ("A", &type0 as Over),
        ("n", &nat),
        ("b", fin_n),
        ("v", vec_a_n),
    ];
    let ty = pi(&mut p, binders, fin_n);
    let (nil, cons) = (p.nil, p.cons);
    let f = function(
        ty,
        vec![
            clause(0, vec![var(0), var(1), var(2), con(nil, vec![])]),
            clause(
                1,
                vec![
                    var(0),
                    var(1),
                    var(2),
                    con(cons, vec![var(3), var(4), var(5)]),
                ],
            ),
        ],
    );
    body(&mut p, 0, None, &[2]);
    body(&mut p, 1, None, &[2]);
    let term = made(compile(&mut p.m, &f));
    // keep A n b v = (elim v as (λ y x'. Id ℕ y n → Fin n)
    //   [ nil        ↦ λ q. J ℕ zero    (λ n' q'. (b' : Fin n') → Fin n') (λ b'. b') n q b
    //   | cons m a t ↦ λ q. J ℕ (suc m) (λ n' q'. (b' : Fin n') (a' : A) (t' : Vec A m) → Fin n')
    //                         (λ b' a' t'. b') n q b a t ]) refl
    // (The motive's y prints as n, the declaration's name for the index; the kernel's method binds a
    // hypothesis after t, which the surface form does not show.)
    // (9.4: the root's eliminator is bound by a `let`, which the model states by a β-redex at `λ ȳ x'. elim_X … ȳ x'`.)
    assert_eq!(
        p.m.show_term(&term),
        "(λ A. (λ n. (λ b. ((λ elim. (λ v. ((elim n v) refl))) (λ y. (λ y. \
         (elim_Vec A (λ n. (λ v'. ((q : (Id ℕ n n)) → (Fin n)))) \
         (λ q. ((J ℕ zero (λ n'. (λ q'. ((b' : (Fin n')) → (Fin n')))) (λ b'. b') n q) b)) \
         (λ p1003. (λ p1004. (λ p1005. (λ p1005'. (λ q. ((J ℕ (suc p1003) \
         (λ n'. (λ q'. ((b' : (Fin n')) → ((p1004' : A) → ((p1005' : (Vec A p1003)) → (Fin n')))))) \
         (λ b'. (λ p1004'. (λ p1005'. b'))) n q) b p1004 p1005)))))) y y)))))))"
    );
    // both clauses by refl
    let (_, a) = p.m.outer("A", p.type0);
    let zero = p.zero_value();
    let fin_zero = p.m.data_value(p.fin, vec![], vec![zero]);
    let (_, b) = p.m.outer("b", fin_zero);
    let nil = p.m.con_value(p.nil, vec![]);
    assert!(holds(&mut p, &term, &[a, zero, b, nil], b, fin_zero));
    let (_, m) = p.m.outer("m", p.nat);
    let (_, x) = p.m.outer("x", a);
    let vec_m = p.vec_ty(a, m);
    let (_, t) = p.m.outer("t", vec_m);
    let suc_m = p.suc_value(m);
    let fin_suc = p.m.data_value(p.fin, vec![], vec![suc_m]);
    let (_, b) = p.m.outer("b", fin_suc);
    let cons = p.m.con_value(p.cons, vec![m, x, t]);
    assert!(holds(&mut p, &term, &[a, suc_m, b, cons], b, fin_suc));
}

#[test]
fn tail() {
    // Section 5's worked example (X/TR1-tail): Refute at nil; Heads, then Field by J', at cons.
    let mut p = Prelude::new();
    let (_, a) = p.m.outer("A", p.type0);
    let vec_suc: Over = &move |p, v| {
        let suc = p.suc_value(v[0]);
        p.vec_ty(a, suc)
    };
    let r_ty = pi(
        &mut p,
        vec![("m", &nat), ("x", vec_suc), ("b", &nat)],
        &type0,
    );
    let (_, r) = p.m.outer("R", r_ty);
    let a_ty: Over = &move |_, _| a;
    let vec_n: Over = &move |p, v| p.vec_ty(a, v[0]);
    let r_at_cons: Over = &move |p, v| {
        let cons = p.m.con_value(p.cons, vec![v[0], v[1], v[2]]);
        apply(p, r, &[v[0], cons, v[3]])
    };
    let rc_binders = vec![("n", &nat as Over), ("a", a_ty), ("v", vec_n), ("b", &nat)];
    let rc_ty = pi(&mut p, rc_binders, r_at_cons);
    let (_, rc) = p.m.outer("rc", rc_ty);
    let goal: Over = &move |p, v| apply(p, r, &[v[0], v[1], v[2]]);
    let ty = pi(&mut p, vec![("m", &nat), ("x", vec_suc), ("b", &nat)], goal);
    let cons = p.cons;
    let f = function(
        ty,
        vec![clause(
            0,
            vec![var(0), con(cons, vec![var(1), var(2), var(3)]), var(4)],
        )],
    );
    body(&mut p, 0, Some(rc), &[0, 2, 3, 4]);
    let term = made(compile(&mut p.m, &f));
    // X/TR1-tail, binder for binder: e₁ prints as q, e' as q', n a v as p1001 p1002 p1003.
    // (9.4: the root's eliminator is bound by a `let`, which the model states by a β-redex at `λ ȳ x'. elim_X … ȳ x'`.)
    assert_eq!(
        p.m.show_term(&term),
        "(λ m. ((λ elim. (λ x. (λ b. ((elim (suc m) x) refl b)))) (λ y. (λ y. (elim_Vec A \
         (λ n. (λ x'. ((q : (Id ℕ n (suc m))) → ((b' : ℕ) → \
         (((R m) (J ℕ n (λ n. (λ q. (Vec A n))) x' (suc m) q)) b'))))) \
         (λ q. (λ b'. (ℕ.no_confusion \
         ((b'' : ℕ) → (((R m) (J ℕ zero (λ n. (λ q. (Vec A n))) nil (suc m) q)) b'')) \
         zero (suc m) q b'))) \
         (λ p1001. (λ p1002. (λ p1003. (λ p1003'. (λ q. (λ b'. (ℕ.no_confusion \
         ((b'' : ℕ) → (((R m) (J ℕ (suc p1001) (λ n. (λ q. (Vec A n))) \
         (cons p1001 p1002 p1003) (suc m) q)) b'')) \
         (suc p1001) (suc m) q \
         (λ q. (λ α. (J' (Id ℕ (suc p1001) (suc m)) (ℕ.ap_suc p1001 m q) \
         (λ q'. (λ x. ((b'' : ℕ) → (((R m) (J ℕ (suc p1001) (λ n. (λ q. (Vec A n))) \
         (cons p1001 p1002 p1003) (suc m) q')) b'')))) \
         (λ b''. ((J' ℕ m \
         (λ p1001'. (λ q'. ((p1002' : A) → ((p1003' : (Vec A p1001')) → ((b''' : ℕ) → \
         (((R m) (J ℕ (suc p1001') (λ n. (λ q. (Vec A n))) (cons p1001' p1002' p1003') (suc m) \
         (ℕ.ap_suc p1001' m q'))) b''')))))) \
         (λ p1002'. (λ p1003'. (λ b'''. (rc m p1002' p1003' b''')))) p1001 q) p1002 p1003 b'')) \
         q α))) b'))))))) y y)))))"
    );
    // the clause by refl
    let (_, m) = p.m.outer("m", p.nat);
    let (_, x) = p.m.outer("a", a);
    let vec_m = p.vec_ty(a, m);
    let (_, v) = p.m.outer("v", vec_m);
    let (_, b) = p.m.outer("b", p.nat);
    let cons = p.m.con_value(p.cons, vec![m, x, v]);
    let expected = apply(&mut p, rc, &[m, x, v, b]);
    let at = apply(&mut p, r, &[m, cons, b]);
    assert!(holds(&mut p, &term, &[m, cons, b], expected, at));
}

#[test]
fn one_element() {
    // X/TR5-one-element: data D : ⊤ → Type 0 ; d : (t : ⊤) → ℕ → D t
    let mut p = Prelude::new();
    let (i, _) = p.m.generic("s", p.top);
    let sort = p.m.declare_data("D", 0, vec![], vec![i]);
    let (t, t_value) = p.m.generic("t", p.top);
    let (n, _) = p.m.generic("n", p.nat);
    let d =
        p.m.declare_con(sort, "d", vec![(t, false), (n, false)], vec![t_value]);
    let top: Over = &|p, _| p.top;
    let d_s: Over = &move |p, v| p.m.data_value(sort, vec![], vec![v[0]]);
    let g_ty = pi(&mut p, vec![("s", top), ("x", d_s), ("b", &nat)], &type0);
    let (_, g) = p.m.outer("G", g_ty);
    let g_at_d: Over = &move |p, v| {
        let whole = p.m.con_value(d, vec![v[0], v[1]]);
        apply(p, g, &[v[0], whole, v[2]])
    };
    let r_ty = pi(&mut p, vec![("t", top), ("n", &nat), ("b", &nat)], g_at_d);
    let (_, r) = p.m.outer("r", r_ty);
    let goal: Over = &move |p, v| apply(p, g, &[v[0], v[1], v[2]]);
    let ty = pi(&mut p, vec![("s", top), ("x", d_s), ("b", &nat)], goal);
    let f = function(
        ty,
        vec![clause(
            0,
            vec![var(0), con(d, vec![var(1), var(2)]), var(3)],
        )],
    );
    body(&mut p, 0, Some(r), &[1, 2, 3]);
    let term = made(compile(&mut p.m, &f));
    // f s x b = (elim x as (λ y x'. (q : Id ⊤ y s) (b' : ℕ) → G s (J ⊤ y (λ k _. D k) x' s q) b')
    //   [ d t n ↦ λ q b'. J ⊤ t (λ _ q'. (b'' : ℕ) → G s (J ⊤ t (λ k _. D k) (d t n) s q') b'')
    //                       (λ b''. r t n b'') s q b' ]) refl b
    // (9.4: the root's eliminator is bound by a `let`, which the model states by a β-redex at `λ ȳ x'. elim_X … ȳ x'`.)
    assert_eq!(
        p.m.show_term(&term),
        "(λ s. ((λ elim. (λ x. (λ b. ((elim s x) refl b)))) (λ y. (λ y. (elim_D \
         (λ s. (λ x'. ((q : (Id ⊤ s s)) → ((b' : ℕ) → \
         (((G s) (J ⊤ s (λ s. (λ q. (D s))) x' s q)) b'))))) \
         (λ p1001. (λ p1002. (λ q. (λ b'. ((J ⊤ p1001 \
         (λ x. (λ q'. ((b'' : ℕ) → \
         (((G s) (J ⊤ p1001 (λ s. (λ q. (D s))) (d p1001 p1002) s q')) b'')))) \
         (λ b''. (r p1001 p1002 b'')) s q) b'))))) y y)))))"
    );
    let [(_, s), (_, t)] = ["s", "t"].map(|name| p.m.outer(name, p.top));
    let [(_, n), (_, b)] = ["n", "b"].map(|name| p.m.outer(name, p.nat));
    let whole = p.m.con_value(d, vec![t, n]);
    let expected = apply(&mut p, r, &[t, n, b]);
    let at = apply(&mut p, g, &[s, whole, b]);
    assert!(holds(&mut p, &term, &[s, whole, b], expected, at));
}

/// `ℕ × ℕ`.
fn nats(p: &mut Prelude, _: &[Val]) -> Val {
    p.pair_ty(p.nat, p.nat)
}

#[test]
fn record() {
    // X/TR4-record: data D : ℕ × ℕ → Type 0 ; d : (a b : ℕ) → D (a , suc b)
    let mut p = Prelude::new();
    let pair = nats(&mut p, &[]);
    let (i, _) = p.m.generic("i", pair);
    let sort = p.m.declare_data("D", 0, vec![], vec![i]);
    let (a, a_value) = p.m.generic("a", p.nat);
    let (b, b_value) = p.m.generic("b", p.nat);
    let suc_b = p.suc_value(b_value);
    let target = p.m.tuple_value(vec![a_value, suc_b]);
    let d =
        p.m.declare_con(sort, "d", vec![(a, false), (b, false)], vec![target]);
    let d_at: Over = &move |p, v| {
        let suc = p.suc_value(v[1]);
        let index = p.m.tuple_value(vec![v[0], suc]);
        p.m.data_value(sort, vec![], vec![index])
    };
    let binders = || vec![("m", &nat as Over), ("n", &nat), ("x", d_at), ("k", &nat)];
    let r_ty = pi(&mut p, binders(), &type0);
    let (_, r) = p.m.outer("R", r_ty);
    let r_at_d: Over = &move |p, v| {
        let whole = p.m.con_value(d, vec![v[0], v[1]]);
        apply(p, r, &[v[0], v[1], whole, v[2]])
    };
    let leaf_ty = pi(&mut p, vec![("a", &nat), ("b", &nat), ("k", &nat)], r_at_d);
    let (_, leaf) = p.m.outer("r", leaf_ty);
    let goal: Over = &move |p, v| apply(p, r, v);
    let ty = pi(&mut p, binders(), goal);
    let f = function(
        ty,
        vec![clause(
            0,
            vec![var(0), var(1), con(d, vec![var(2), var(3)]), var(4)],
        )],
    );
    body(&mut p, 0, Some(leaf), &[2, 3, 4]);
    let term = made(compile(&mut p.m, &f));
    // Record; Field a ≔ m by J'; Heads; Field b ≔ n by J'. 7.2's own term, piece by piece (X/TR4's apQ, ncQ):
    let print = p.m.show_term(&term);
    let v = "⟨p1002 , (suc p1003)⟩";
    // Q₂(b, r, e) = Id L[b] (J A₁ v₁ (λ k _. L[k]) v⁺ b e) r
    let q2 =
        |b: &str, r: &str| format!("(Id ℕ (J ℕ p1002 (λ c0. (λ x. ℕ)) (suc p1003) {b} q) {r})");
    // ap's J: J A₁ v₁ (λ b e. (r : L[b]) → Q₂(b, r, e) → Id T v ⟨b , r⟩)
    //           (λ r e₂. J L[v₁] v⁺ (λ r' _. Id T v ⟨v₁ , r'⟩) refl r e₂)
    let ap = format!(
        "J ℕ p1002 (λ c0. (λ q. ((x : ℕ) → ((q : {}) → (Id ⟪ℕ × ℕ⟫ {v} ⟨c0 , x⟩))))) \
         (λ x. (λ q. (J ℕ (suc p1003) (λ x. (λ x. (Id ⟪ℕ × ℕ⟫ {v} ⟨p1002 , x⟩))) refl x q)))",
        q2("c0", "x")
    );
    let r_goal = "((k'' : ℕ) → ((((R m) n) \
                  (J ⟪ℕ × ℕ⟫ ⟨p1002 , (suc p1003)⟩ (λ i. (λ q. (D i))) (d p1002 p1003) ⟨m , (suc n)⟩ q)) k''))";
    // J T v (λ u' e'. ((q₁ : Id A₁ v₁ u'₁) (q₂ : Q₂(u'₁, u'⁺, q₁)) (α : Id (Id T v u') e' ap) → R) → R)
    //       (λ k. k refl refl refl) u q
