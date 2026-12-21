// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The interface's tests, on the model: 2.9's table on small values; section 6's worked example, in
//! both orders; stops; the state's operations; target places and the block; the initial state.
//! That a token cannot be forged is held by the doc tests of the crate's first page.

use super::prelude::Prelude;
use super::{M, MetaId, Span, Val, VarId};
use crate::judge::{self, AllStay, Elements, Head, TypeOrValue};
use crate::sem::{
    Ask, Asked, Bound, Client, ClosedBy, ElimHead, FaceKind, Hint, Open, Premise, Rule, SegEntry,
    Segment, Sem, SortOf, TypeHead, Typed, ValueHead,
};
use crate::state::{
    CaseInHand, Entry, Equation, FieldNow, Label, NodeId, Role, State, TargetPlace, TargetStep,
    Variable,
};
use crate::stop::{Asking, finish};
use crate::text::{Body, Clause, ClauseId, Form, Function, FunctionId, Pat, PatVar, Plicity};
use crate::why::{Ended, Why};

const BY: Asked = Asked {
    rule: Rule::Binder,
    premise: Premise::OtherSide,
};

fn ok<R>(answer: Result<R, crate::stop::Stop>) -> R {
    answer.unwrap_or_else(|_| panic!("a judgment stopped"))
}

fn fresh(ty: Val, p: &mut Prelude) -> Bound<M> {
    Bound::fresh(&mut p.m, ty, Hint::Nothing)
}

fn segment(bounds: &[Bound<M>]) -> Segment<M> {
    Segment {
        entries: bounds.iter().map(|b| SegEntry::Variable(*b)).collect(),
    }
}

/// The head form of a value at its type; none at a type with one element, where it cannot be asked.
fn head(value: Val, ty: Val, p: &mut Prelude) -> Ask<Option<Head<M>>> {
    match judge::elements(&mut p.m, ty)? {
        Ok(_) => Ok(None),
        Err(more) => judge::value_head(&mut p.m, value, &more).map(Some),
    }
}

fn is_variable(value: Val, ty: Val, p: &mut Prelude) -> Option<VarId> {
    match ok(head(value, ty, p)) {
        Some(Head::Variable(x)) => Some(x),
        _ => None,
    }
}

// ---- 2.9: which answers are kept

#[test]
fn a_types_head_form_is_kept_and_none_blocked_on_gamma_is_not() {
    let mut p = Prelude::new();
    let family = p.m.arrow(p.nat, p.type0);
    let (f, f_value) = p.m.outer("F", family);
    let (_, a) = p.m.outer("a", p.nat);
    let stuck = ok(p.m.apply(f_value, a));
    assert!(matches!(
        ok(crate::judge::type_head_or_none(&mut p.m, stuck).map(|h| h.0)),
        TypeHead::Stuck
    ));
    // at F := λ _. ℕ the same type has a head form: a "none, blocked on Γ" is not kept by σ
    let (x, _) = p.m.generic("_", p.nat);
    let constant = p.m.lam_value(x, p.nat);
    let at_sigma = ok(p.m.instance(stuck, &[(f, constant)]));
    assert!(matches!(
        ok(crate::judge::type_head_or_none(&mut p.m, at_sigma).map(|h| h.0)),
        TypeHead::Data { .. }
    ));
    // a head form is kept
    let vec = p.vec_ty(stuck, a);
    let vec_at_sigma = ok(p.m.instance(vec, &[(f, constant)]));
    for ty in [vec, vec_at_sigma] {
        let TypeHead::Data {
            sort, ps, indices, ..
        } = ok(crate::judge::type_head_or_none(&mut p.m, ty).map(|h| h.0))
        else {
            panic!("Vec is a data type")
        };
        assert!(sort == p.vec && ps.len() == 1 && indices.len() == 1);
    }
}

#[test]
fn a_value_is_a_variable_up_to_eta_and_a_variable_of_gamma_is_other() {
    let mut p = Prelude::new();
    let n = fresh(p.nat, &mut p);
    assert_eq!(is_variable(n.value, p.nat, &mut p), Some(n.var));
    let suc_n = p.suc_value(n.value);
    let suc = p.suc;
    assert!(matches!(
        ok(head(suc_n, p.nat, &mut p)),
        Some(Head::Con { con, fields }) if con == suc && fields.len() == 1
    ));
    let (_, a) = p.m.outer("a", p.nat);
    assert!(matches!(ok(head(a, p.nat, &mut p)), Some(Head::Other)));

    // `λ x. ((w x).0 , (w x).1)` IS w at `ℕ → ℕ × ℕ`, and no η-reduction of the spelling finds it (19.2)
    let pair = p.pair_ty(p.nat, p.nat);
    let fun = p.m.arrow(p.nat, pair);
    let w = fresh(fun, &mut p);
    let (x, x_value) = p.m.generic("x", p.nat);
    let wx = ok(p.m.apply(w.value, x_value));
    let (f0, f1) = (p.m.field(p.pair, 0), p.m.field(p.pair, 1));
    let parts = vec![ok(p.m.project(wx, f0)), ok(p.m.project(wx, f1))];
    let tuple = p.m.tuple_value(parts);
    let expanded = p.m.lam_value(x, tuple);
    assert_eq!(is_variable(expanded, fun, &mut p), Some(w.var));

    // a component
    let q = fresh(pair, &mut p);
    let q0 = ok(p.m.project(q.value, f0));
    assert!(matches!(
        ok(head(q0, p.nat, &mut p)),
        Some(Head::Component { of, path }) if of == q.var && path == vec![f0]
    ));
}

/// 2.3's last line, held by the interface: at a type with one element the value's head form is not asked,
/// whichever of the type's spellings is in hand: a live variable of Δ, a variable of Γ applied, the η-long form.
#[test]
fn at_a_type_with_one_element_no_head_form_is_asked() {
    let mut p = Prelude::new();
    let into_unit = p.m.arrow(p.nat, p.top);
    let g = Bound::fresh(&mut p.m, into_unit, Hint::Nothing);
    let to_that = p.m.arrow(p.nat, into_unit);
    let (_, h) = p.m.outer("h", to_that);
    let (_, n) = p.m.outer("n", p.nat);
    let hn = ok(p.m.apply(h, n));
    let (x, _) = p.m.generic("_", p.nat);
    let unit = p.m.tuple_value(Vec::new());
    let long = p.m.lam_value(x, unit);
    // the only way to a value's head form is a token that this type does not give
    assert!(ok(judge::elements(&mut p.m, into_unit)).is_ok());
    for value in [g.value, hn, long] {
        assert!(ok(head(value, into_unit, &mut p)).is_none());
    }
    // and at a data type or a universe the token comes with the head form, One element unasked
    let universe = p.m.universe_value(0);
    for ty in [p.nat, universe] {
        let (_, elements) = ok(judge::type_head_or_none(&mut p.m, ty));
        assert!(matches!(elements, Elements::MoreThanOne(_)));
    }
}

#[test]
fn other_and_a_failed_conversion_are_turned_by_an_instance() {
    // section 2's worked example, with g for h: `g n` is *other* at the base and `var n` at g := id
    let mut p = Prelude::new();
    let endo = p.m.arrow(p.nat, p.nat);
    let (g, g_value) = p.m.outer("g", endo);
    let n = fresh(p.nat, &mut p);
    let gn = ok(p.m.apply(g_value, n.value));
    assert!(matches!(ok(head(gn, p.nat, &mut p)), Some(Head::Other)));
    assert!(ok(judge::converts(&mut p.m, gn, n.value, p.nat)).is_err());
    let (x, x_value) = p.m.generic("x", p.nat);
    let id = p.m.lam_value(x, x_value);
    let at_sigma = ok(p.m.instance(gn, &[(g, id)]));
    assert_eq!(is_variable(at_sigma, p.nat, &mut p), Some(n.var));
    assert!(ok(judge::converts(&mut p.m, at_sigma, n.value, p.nat)).is_ok());
    // a conversion that holds is kept
    let gn_again = ok(p.m.apply(g_value, n.value));
    assert!(ok(judge::converts(&mut p.m, gn, gn_again, p.nat)).is_ok());
}

#[test]
fn one_element() {
    // 2.6's runs: yes at a record with no field, `ℕ → ⊤`, `⊤ × ⊤`; no at a data type with one constructor
    let mut p = Prelude::new();
    let into_top = p.m.arrow(p.nat, p.top);
    let tops = p.pair_ty(p.top, p.top);
    for ty in [p.top, into_top, tops] {
        assert!(ok(judge::elements(&mut p.m, ty)).is_ok());
    }
    let u1 = p.m.declare_data("U1", 0, vec![], vec![]);
    p.m.declare_con(u1, "u1", vec![], vec![]);
    let u1 = p.m.data_value(u1, vec![], vec![]);
    let half = p.pair_ty(p.top, p.nat);
    for ty in [u1, p.nat, p.bottom, half] {
        assert!(ok(judge::elements(&mut p.m, ty)).is_err());
    }
    // "one element: no" is turned by an instance
    let (a, a_value) = p.m.outer("A", p.type0);
    assert!(ok(judge::elements(&mut p.m, a_value)).is_err());
    let at_sigma = ok(p.m.instance(a_value, &[(a, p.top)]));
    assert!(ok(judge::elements(&mut p.m, at_sigma)).is_ok());
}

#[test]
fn sorts_and_levels() {
    let mut p = Prelude::new();
    assert!(matches!(ok(p.m.sort(p.nat)), SortOf::Kan(0)));
    assert!(matches!(ok(p.m.sort(p.type0)), SortOf::Kan(1)));
    let pre = p.m.pretype();
    let into_pre = p.m.arrow(p.nat, pre);
    assert!(ok(p.m.sort(pre)).is_pretype() && ok(p.m.sort(into_pre)).is_pretype());
    // a type that is stuck on a variable is a Kan type (15.1)
    let (_, a) = p.m.outer("A", p.type0);
    assert!(matches!(ok(p.m.sort(a)), SortOf::Kan(0)));
    assert!(ok(p.m.lv_absorbs(1, 0)) && !ok(p.m.lv_absorbs(0, 1)) && p.m.lv_join(0, 1) == 1);
}

// ---- section 6: the worked example

/// `f : ℕ → ⊤`, `g : ⊤ → ℕ`, made by `bind` in Γ or in Δ; then `g (f n)`.
fn g_of_f_of_n(p: &mut Prelude, f: Val, g: Val, n: Val) -> Val {
    let fn_ = ok(p.m.apply(f, n));
    ok(p.m.apply(g, fn_))
}

#[test]
fn lives_before_though_the_read_back_names_n() {
    // Γ = f , g ; Δ = n , q₂ : Id ℕ (g (f n)) n
    let mut p = Prelude::new();
    let (to_top, from_top) = (p.m.arrow(p.nat, p.top), p.m.arrow(p.top, p.nat));
    let (_, f) = p.m.outer("f", to_top);
    let (_, g) = p.m.outer("g", from_top);
    let n = fresh(p.nat, &mut p);
    let t = g_of_f_of_n(&mut p, f, g, n.value);
    let id = p.m.id_type(0, p.nat, t, n.value);
    let q2 = fresh(id, &mut p);
    let from = AllStay::of_all(n.var, segment(&[n, q2]));
    let yes = ok(judge::lives_before(
        &mut p.m,
        Typed {
            value: t,
            ty: p.nat,
        },
        n.var,
        BY,
        &from,
    ));
    let Ok(yes) = yes else {
        panic!("g (f n) lives before n: f n and f n' convert at ⊤")
    };
    assert!(yes.before() == n.var);
    // the witness names nothing that the copy takes (17.1, W1), and W2 was asked in `witness`
    let Ok(witnessed) = ok(judge::witness(&mut p.m, yes, Client::Solution)) else {
        panic!("W2 holds")
    };
    assert_eq!(p.m.show(witnessed.witness()), "(g ⟨⟩)");
    // `refl : Id ℕ n n` mentions nothing, and its type does (6.4): the type is asked all the same
    let refl = p.m.refl_at(p.nat, n.value);
    let refl_ty = p.m.id_type(0, p.nat, n.value, n.value);
    let no = ok(judge::lives_before(
        &mut p.m,
        Typed {
            value: refl,
            ty: refl_ty,
        },
        n.var,
        BY,
        &from,
    ));
    let Err(no) = no else {
        panic!("Id ℕ n n does not live before n")
    };
    assert!(no.into_parts().asked_of == TypeOrValue::Type);
}

#[test]
fn a_crossing_in_the_other_order() {
    // Δ = n , f , g , q₂: the copy is g' (f' n'), and the answer is no
    let mut p = Prelude::new();
    let (to_top, from_top) = (p.m.arrow(p.nat, p.top), p.m.arrow(p.top, p.nat));
    let n = fresh(p.nat, &mut p);
    let f = fresh(to_top, &mut p);
    let g = fresh(from_top, &mut p);
    let t = g_of_f_of_n(&mut p, f.value, g.value, n.value);
    let id = p.m.id_type(0, p.nat, t, n.value);
    let q2 = fresh(id, &mut p);
    let from = AllStay::of_all(n.var, segment(&[n, f, g, q2]));
    let t = Typed {
        value: t,
        ty: p.nat,
    };
    let Err(no) = ok(judge::lives_before(&mut p.m, t, n.var, BY, &from)) else {
        panic!("a crossing")
    };
    let parts = no.into_parts();
    assert!(parts.asked_of == TypeOrValue::Value && parts.w == n.var && parts.by == BY);
    assert!(
        parts.last.is_none(),
        "nothing is sought for a refusal's sake in the first run (18.2)"
    );
    assert!(parts.copies.entries.len() == 4);
    let (a, b, at) = parts.differs.into_parts();
    assert_eq!(
        (p.m.show(a), p.m.show(b)),
        ("(x (x x))".to_owned(), "(x' (x' x'))".to_owned())
    );
    assert!(at.is_some());
    // the second run seeks: t lives before q₂ and not before g
    p.m.second_run = true;
    let Err(no) = ok(judge::lives_before(&mut p.m, t, n.var, BY, &from)) else {
        panic!("a crossing")
    };
    assert!(no.into_parts().last == Some(g.var));
}

// ---- 19.7: stops are sticky

#[test]
fn after_the_first_stop_every_question_stops_and_finish_tells_the_first() {
    let mut p = Prelude::new();
    let hole = p.m.meta(MetaId(7));
    assert!(
        crate::judge::type_head_or_none(&mut p.m, hole)
            .map(|h| h.0)
            .is_err()
    );
    p.m.fuel = 0; // a limit would be met now, but the match has stopped already
    let Err(stop) = crate::judge::type_head_or_none(&mut p.m, p.nat).map(|h| h.0) else {
        panic!("a stop is sticky")
    };
    let asking = Asking::of(Asked::new(Rule::Split, Premise::TypeHead), Vec::new());
    let failed = finish(&mut p.m, stop, asking, Label::empty(Form::Clauses), Span(0));
    let (why, ..) = failed.into_parts();
    assert!(
        matches!(why, Why::WaitsOn { meta: MetaId(7), asked, .. } if asked.rule == Rule::Split)
    );
}

#[test]
fn a_limit_is_a_stop() {
    let mut p = Prelude::new();
    p.m.fuel = 0;
    let Err(stop) = p.m.sort(p.nat) else {
        panic!("no step is left")
    };
    let asking = Asking::of(Asked::new(Rule::Root, Premise::GoalSort), Vec::new());
    let failed = finish(&mut p.m, stop, asking, Label::empty(Form::Clauses), Span(0));
    assert!(matches!(failed.into_parts().0, Why::Limit { .. }));
}

// ---- section 3: the state's operations

fn variable(p: &mut Prelude, bound: Bound<M>, role: Role<M>) -> Entry<M> {
    let sort = ok(p.m.sort(bound.ty));
    Entry::Variable(Variable {
        bound,
        sort,
        role,
        place: None,
    })
}

fn types_of(p: &Prelude, st: &State<M>) -> Vec<String> {
    st.delta
        .iter()
        .filter_map(Entry::as_variable)
        .map(|v| p.m.show(v.bound.ty))
        .collect()
}

#[test]
fn a_solution_takes_w_and_q_out_and_puts_what_it_bound_again_last() {
    // the end of section 3's worked example, shortened:
    // m , n° , h , q : Id ℕ (suc m) n° , w° : Vec B n° ⊢ Vec B n°, and then n° ≔ suc m.
    // (h stands after n° only to be left out, as a block's field is: 6.3.)
    let mut p = Prelude::new();
    let (_, b) = p.m.outer("B", p.type0);
    let m = fresh(p.nat, &mut p);
    let n = fresh(p.nat, &mut p);
    let h = fresh(p.nat, &mut p);
    let suc_m = p.suc_value(m.value);
    let id = p.m.id_type(0, p.nat, suc_m, n.value);
    let q = fresh(id, &mut p);
    let vec_n = p.vec_ty(b, n.value);
    let w = fresh(vec_n, &mut p);
    let equation = Equation {
        ty: p.nat,
        target: Typed {
            value: suc_m,
            ty: p.nat,
        },
        scrutinee: Typed {
            value: n.value,
            ty: p.nat,
        },
        place: Some(TargetPlace::index(0)),
        level: 0,
        later_fields: Vec::new(),
        index: 0,
        put_by: NodeId(0),
    };
    let mut st = State::empty(Form::Clauses, vec_n);
    st.delta = vec![
        variable(&mut p, m, Role::Argument),
        variable(&mut p, n, Role::Copy { node: NodeId(0) }),
        variable(&mut p, h, Role::Argument),
        variable(&mut p, q, Role::Equation(Box::new(equation))),
        variable(&mut p, w, Role::Argument),
    ];
    assert!(st.equation_in_hand().is_some_and(|e| e.q.var == q.var));
    let at_n = st.position(n.var).unwrap();
    let xi = st.movable_after(at_n, &[h.var, q.var]);
    assert!(xi == vec![w.var]);
    let refl = p.m.refl_at(p.nat, suc_m);
    let puts = vec![(n.var, suc_m), (q.var, refl)];
    let again = ok(st.bind_again(&mut p.m, puts, &[n.var, q.var], &xi, BY));
    assert!(again.old.len() == 1 && again.old[0].key() == w.var && again.new[0].key() != w.var);
    assert_eq!(types_of(&p, &st), ["ℕ", "ℕ", "(Vec B (suc x))"]);
    assert_eq!(p.m.show(st.goal), "(Vec B (suc x))");
    assert!(st.position(n.var).is_none() && st.position(w.var).is_none());
    assert!(
        st.delta[1].key() == h.var,
        "what was left out keeps its place"
    );
    assert!(st.equation_in_hand().is_none());
    assert!(st.gone.entries.len() == 3, "n°, q, and w°'s old binder");
    assert!(matches!(ok(st.check(&mut p.m)), Ok(())));
}

#[test]
fn what_is_at_a_pretype_stays() {
    let mut p = Prelude::new();
    let pre = p.m.pretype();
    let x = fresh(p.nat, &mut p);
    let e = fresh(pre, &mut p);
    let y = fresh(p.nat, &mut p);
    let mut st = State::empty(Form::Clauses, p.nat);
    st.delta = vec![
        variable(&mut p, x, Role::Argument),
        variable(&mut p, e, Role::Argument),
        variable(&mut p, y, Role::Argument),
    ];
    assert!(st.movable_after(0, &[]) == vec![y.var]);
    let stays = st.variables_that_stay_after(0);
    assert!(stays.len() == 1 && stays[0].var == e.var);
    // 15.2's premise, of all that stays at once: the token's list is as long as what stays
    let from = st.segment(&[x.var, y.var]);
    let Ok(all) = ok(judge::what_stays(&mut p.m, &st, x.var, BY, &from)) else {
        panic!("the pretype names nothing")
    };
    assert!(all.before() == x.var && all.yeses().len() == 1);
}

// ---- 3.6, 3.7: target places and the block

#[test]
fn places_and_the_block() {
    // 3.7's run: c : (f g : ℕ) → D f (plus f g)
    let mut p = Prelude::new();
    let binary = {
        let endo = p.m.arrow(p.nat, p.nat);
        p.m.arrow(p.nat, endo)
    };
    let (_, plus) = p.m.outer("plus", binary);
    let (i1, _) = p.m.generic("i", p.nat);
    let (i2, _) = p.m.generic("j", p.nat);
    let d = p.m.declare_data("D", 0, vec![], vec![i1, i2]);
    let (f, f_value) = p.m.generic("f", p.nat);
    let (g, g_value) = p.m.generic("g", p.nat);
    let sum = {
        let plus_f = ok(p.m.apply(plus, f_value));
        ok(p.m.apply(plus_f, g_value))
    };
    p.m.declare_con(d, "c", vec![(f, false), (g, false)], vec![f_value, sum]);
    let declared = ok(p.m.declared(d, Span(0)));
    assert!(
        declared.indices == 2 && declared.rests_on.iter().all(Vec::is_empty) && !declared.mutual()
    );
    let c = &declared.cons[0];
    // (1) holds the field f: a bare place
    assert!(
        c.at_place(&TargetPlace::index(0))
            .bare()
            .is_some_and(|(k, path)| k == 0 && path.is_empty())
    );
    // (2) holds something else, which names both fields
    let second = c.at_place(&TargetPlace::index(1));
    assert!(second.bare().is_none() && second.names.iter().eq([0, 1]));
    // past what the declared target has, the place holds nothing, and names what the last point names
    let past = c.at_place(&TargetPlace::index(1).then(TargetStep::Con(p.suc, 0)));
    assert!(past.holds.is_none() && past.names.iter().eq([0, 1]));

    let (bf, bg) = (fresh(p.nat, &mut p), fresh(p.nat, &mut p));
    let mut st = State::empty(Form::Clauses, p.nat);
    st.delta = vec![
        variable(
            &mut p,
            bf,
            Role::Field {
                position: 0,
                path: Vec::new(),
            },
        ),
        variable(
            &mut p,
            bg,
            Role::Field {
                position: 1,
                path: Vec::new(),
            },
        ),
    ];
    st.case = Some(CaseInHand {
        node: NodeId(0),
        declared,
        con: 0,
        fields: vec![FieldNow::Unsolved(bf.var), FieldNow::Unsolved(bg.var)],
        cubes_before: Vec::new(),
        at: Span(0),
    });
    let side = Typed {
        value: bf.value,
        ty: p.nat,
    };
    let mut equation = Equation {
        ty: p.nat,
        target: side,
        scrutinee: side,
        place: Some(TargetPlace::index(1)),
        level: 0,
        later_fields: Vec::new(),
        index: 1,
        put_by: NodeId(0),
    };
    assert!(st.block(&equation, None) == vec![bf.var, bg.var]);
    // less the fields that are solved
    st.take_out(bf.var);
    assert!(st.block(&equation, None) == vec![bg.var]);
    // an equation with no place has an empty block
    equation.place = None;
    assert!(st.block(&equation, None).is_empty());
}

// ---- 3.8: the initial state

fn clause(id: u32, explicit: usize) -> Clause<M> {
    Clause {
        id: ClauseId(id),
        at: Span(id),
        explicit: (0..explicit)
            .map(|k| Pat::Variable {
                name: PatVar(k as u32),
                at: Span(100 + k as u32),
            })
            .collect(),
        named: Vec::new(),
        body: Body::Term,
        calls: Vec::new(),
    }
}

/// `(A : Type 0) {n : ℕ} → Vec A n → ℕ → ℕ`
fn a_declared_type(p: &mut Prelude) -> Val {
    let (a, a_value) = p.m.generic("A", p.type0);
    let (n, n_value) = p.m.generic("n", p.nat);
    let vec = p.vec_ty(a_value, n_value);
    let rest = p.m.arrow(p.nat, p.nat);
    let from_vec = p.m.arrow(vec, rest);
    let from_n = p.m.pi_value(n, from_vec);
    p.m.pi_value(a, from_n)
}

#[test]
fn the_initial_state_has_the_binders_that_the_clauses_fill() {
    let mut p = Prelude::new();
    let ty = a_declared_type(&mut p);
    let f = Function {
        id: FunctionId(0),
        at: Span(9),
        ty,
        binders: vec![Plicity::Explicit, Plicity::Implicit],
        explicit: 2,
        clauses: vec![clause(0, 2), clause(1, 2)],
    };
    let Ok(st) = State::initial(&mut p.m, Form::Clauses, &f) else {
        panic!("admitted")
    };
    // A, the implicit n that stands between, and the vector; the last ℕ stays in the goal
    assert_eq!(types_of(&p, &st), ["Type0", "ℕ", "(Vec A n)"]);
    assert_eq!(p.m.show(st.goal), "((_ : ℕ) → ℕ)");
    assert!(st.label.columns.len() == 3 && st.label.in_order() == st.label.columns);
    let implicit: Vec<bool> = st
        .label
        .columns
        .iter()
        .map(|s| st.label.row(*s).implicit)
        .collect();
    assert!(implicit == [false, true, false]);
    for (entry, slot) in st.delta.iter().zip(&st.label.columns) {
        assert!(
            st.label.row(*slot).own == Some(entry.key()),
            "at the start a slot holds its own variable"
        );
    }
    assert!(matches!(ok(st.check(&mut p.m)), Ok(())));
}

#[test]
fn clauses_of_two_lengths_or_too_long_are_refused() {
    let mut p = Prelude::new();
    let ty = a_declared_type(&mut p);
    for clauses in [vec![clause(0, 2), clause(1, 1)], vec![clause(0, 4)]] {
        let f = Function {
            id: FunctionId(0),
            at: Span(9),
            ty,
            binders: vec![Plicity::Explicit, Plicity::Implicit],
            explicit: clauses[0].explicit.len(),
            clauses,
        };
        let Err(Ended::Refused(failed)) = State::initial(&mut p.m, Form::Clauses, &f) else {
            panic!("refused")
        };
        assert!(matches!(failed.into_parts().0, Why::Arity { .. }));
    }
}

#[test]
fn the_pages_example() {
    let mut p = Prelude::new();
    // declare a family:  data E : ℕ → Type 0 ;  c : (m : ℕ) → E (suc m)
    let (i, _) = p.m.generic("i", p.nat);
    let e = p.m.declare_data("E", 0, vec![], vec![i]);
    let (m, m_value) = p.m.generic("m", p.nat);
    let suc_m = p.suc_value(m_value);
    let c = p.m.declare_con(e, "c", vec![(m, false)], vec![suc_m]);
    // make a state:  n : ℕ , x : E n ⊢ ℕ,  from  f : (n : ℕ) (x : E n) → ℕ  and one clause  f n x = …
    let (n, n_value) = p.m.generic("n", p.nat);
    let e_n = p.m.data_value(e, vec![], vec![n_value]);
    let (x, _) = p.m.generic("x", e_n);
    let from_x = p.m.pi_value(x, p.nat);
    let ty = p.m.pi_value(n, from_x);
    let f = Function {
        id: FunctionId(0),
        at: Span(0),
        ty,
        binders: Vec::new(),
        explicit: 2,
        clauses: vec![clause(0, 2)],
    };
    let Ok(st) = State::initial(&mut p.m, Form::Clauses, &f) else {
        panic!("refused")
    };
    // ask judgments:  x's type is E at an index that IS the live variable n
    let x = st.delta[1].as_variable().unwrap().bound;
    let TypeHead::Data { sort, indices, .. } =
        ok(crate::judge::type_head_or_none(&mut p.m, x.ty).map(|h| h.0))
    else {
        panic!("no data")
    };
    assert!(sort == e);
    assert_eq!(
        is_variable(indices[0].value, indices[0].ty, &mut p),
        Some(st.delta[0].key())
    );
    // instantiate a declaration:  c's field, and its target at a value for the field
    let tele = ok(p.m.con_tele(c, &[], &[]));
    let field_ty = ok(p.m.tele_type(&tele.fields, &[]));
    let field = Bound::fresh(&mut p.m, field_ty, Hint::Field(c, 0));
    let target = ok(p.m.con_target(&tele, &[field.value]));
    assert_eq!(p.m.show(target[0].value), "(suc m)");
    // build a term, print it, evaluate it
    let (var, arg) = (p.m.var(x.var), p.m.var(field.var));
    let lam = p.m.lam(x.var, var);
    let tm = Sem::app(&mut p.m, lam, vec![arg]);
    assert_eq!(p.m.show_term(&tm), "((λ x. x) m)");
    let value = ok(p.m.eval(&tm));
    assert_eq!(p.m.show(value), "m");
}

// ---- the model's eliminator

#[test]
fn an_emitted_eliminator_computes_and_a_stuck_one_converts_with_itself() {
    use crate::sem::ElimHead;
    // plus k m = elim_ℕ (λ _. ℕ) m (λ n h. suc h) k
    let mut p = Prelude::new();
    let (k, m) = (fresh(p.nat, &mut p), fresh(p.nat, &mut p));
    let (x, n, h) = (
        fresh(p.nat, &mut p),
        fresh(p.nat, &mut p),
        fresh(p.nat, &mut p),
    );
    let nat = ok(p.m.quote(p.nat));
    let motive = p.m.lam(x.var, nat);
    let head = ElimHead {
        sort: p.nat_sort,
        levels: Vec::new(),
        motive_level: 0,
        ps: Vec::new(),
        motive,
        siblings: Vec::new(),
    };
    assert_eq!(
        {
            let ty = ok(p.m.method_type(p.suc, &head, &[]));
            p.m.show(ty)
        },
        "((n : ℕ) → ((h_n : ℕ) → ℕ))"
    );
    let suc_h = {
        let h = p.m.var(h.var);
        p.m.con_tm(p.suc, &[], Vec::new(), vec![h])
    };
    let step = {
        let inner = p.m.lam(h.var, suc_h);
        p.m.lam(n.var, inner)
    };
    let (base, scrutinee) = (p.m.var(m.var), p.m.var(k.var));
    let plus = p.m.elim(&head, vec![base, step], Vec::new(), scrutinee);
    let stuck = ok(p.m.eval(&plus));
    let again = ok(p.m.eval(&plus));
    assert!(ok(judge::converts(&mut p.m, stuck, again, p.nat)).is_ok());
    // at k := suc (suc zero) it computes: suc (suc m)
    let two = {
        let z = p.zero_value();
        let one = p.suc_value(z);
        p.suc_value(one)
    };
    let rho = p.m.bind(&[(k.var, two)]);
    let value = ok(p.m.under(stuck, &rho));
    let expected = {
        let one = p.suc_value(m.value);
        p.suc_value(one)
    };
    assert!(ok(judge::converts(&mut p.m, value, expected, p.nat)).is_ok());
    // another method, another neutral
    let other = {
        let b = p.m.var(k.var);
        let s = p.m.var(k.var);
        let step = {
            let v = p.m.var(n.var);
            let inner = p.m.lam(h.var, v);
            p.m.lam(n.var, inner)
        };
        p.m.elim(&head, vec![b, step], Vec::new(), s)
    };
    let other = ok(p.m.eval(&other));
    assert!(ok(judge::converts(&mut p.m, stuck, other, p.nat)).is_err());
}

// ---- the model's derived definitions (9.6), and its third answer

#[test]
fn the_derived_definitions_compute() {
    use crate::sem::Derived;
    let mut p = Prelude::new();
    let (nat_sort, suc) = (p.nat_sort, p.suc);
    let m = fresh(p.nat, &mut p);
    let derived = |p: &mut Prelude, which| {
        let tm = ok(p.m.derived(nat_sort, which, &[], Span(0)));
        ok(p.m.eval(&tm))
    };
    let apply = |p: &mut Prelude, mut f: Val, args: &[Val]| {
        for a in args {
            f = ok(p.m.apply(f, *a));
        }
        f
    };
    let refl = p.m.refl_at(p.nat, m.value);
    // ℕ.ap_suc m m refl ≡ refl, and it is stuck on a variable
    let ap = derived(&mut p, Derived::Ap(suc));
    let at_refl = apply(&mut p, ap, &[m.value, m.value, refl]);
    assert_eq!(p.m.show(at_refl), "refl");
    let id = p.m.id_type(0, p.nat, m.value, m.value);
    let q = fresh(id, &mut p);
    let stuck = apply(&mut p, ap, &[m.value, m.value, q.value]);
    assert_eq!(p.m.show(stuck), "(ℕ.ap_suc x x x)");
    // a stuck one converts with itself under a copy that rebuilds its arguments
    let zero = p.zero_value();
    let one = p.suc_value(zero);
    let at_one = apply(&mut p, ap, &[one, one, q.value]);
    let rho = p.m.bind(&[(m.var, zero)]);
    let rebuilt = ok(p.m.under(at_one, &rho));
    let suc_one = p.suc_value(one);
    let ty = p.m.id_type(0, p.nat, suc_one, suc_one);
    assert!(ok(judge::converts(&mut p.m, at_one, rebuilt, ty)).is_ok());
    // and when q is solved by refl it computes
    let rho = p.m.bind(&[(q.var, refl)]);
    let solved = ok(p.m.under(stuck, &rho));
    assert_eq!(p.m.show(solved), "refl");
    // ℕ.no_confusion R (suc m) (suc m) refl k ≡ k refl refl
    let (_, r) = p.m.outer("R", p.type0);
    let (_, k) = p.m.outer("k", p.type0);
    let suc_m = p.suc_value(m.value);
    let no_confusion = derived(&mut p, Derived::NoConfusion);
    let fired = apply(&mut p, no_confusion, &[r, suc_m, suc_m, refl, k]);
    assert_eq!(p.m.show(fired), "((k refl) refl)");
    // ℕ.Below P (suc m) is the record type of P m and ℕ.Below P m
    let family = p.m.arrow(p.nat, p.type0);
    let (_, motive) = p.m.outer("P", family);
    let below = derived(&mut p, Derived::Below);
    let at_suc = apply(&mut p, below, &[motive, suc_m]);
    assert_eq!(p.m.show(at_suc), "⟪(P x) × (ℕ.Below P x)⟫");
    // ℕ.rec_below P F (suc zero) ≡ F (suc zero) ⟨F zero ⟨⟩ , ⟨⟩⟩
    let (_, step) = p.m.outer("F", p.type0);
    let rec_below = derived(&mut p, Derived::RecBelow);
    let value = apply(&mut p, rec_below, &[motive, step, one]);
    assert_eq!(p.m.show(value), "((F (suc zero)) ⟨((F zero) ⟨⟩) , ⟨⟩⟩)");
}

#[test]
fn what_is_stuck_on_a_metavariable_waits() {
    // 2.11: no rule treats *waits* as *none*; 16.2: a no only if it fails whatever ?m is solved by
    let ask = |f: &dyn Fn(&mut Prelude, Val) -> bool| {
        let mut p = Prelude::new();
        let hole = p.m.meta(MetaId(3));
        let zero = p.zero_value();
        let spine = ok(p.m.apply(hole, zero));
        assert!(f(&mut p, spine), "it must stop");
        assert!(p.m.aside(|_| ()).1.is_none());
        let asking = Asking::of(BY, Vec::new());
        let stop = crate::stop::Stop::made_by_the_implementation();
        let failed = finish(&mut p.m, stop, asking, Label::empty(Form::Clauses), Span(0));
        assert!(matches!(
            failed.into_parts().0,
            Why::WaitsOn {
                meta: MetaId(3),
                ..
            }
        ));
    };
    ask(&|p, spine| {
        crate::judge::type_head_or_none(&mut p.m, spine)
            .map(|h| h.0)
            .is_err()
    });
    ask(&|p, spine| p.m.sort(spine).is_err());
    ask(&|p, spine| head(spine, p.nat, p).is_err());
    ask(&|p, spine| {
        let zero = p.zero_value();
        judge::converts(&mut p.m, zero, spine, p.nat).is_err()
    });
}

#[test]
fn a_wait_aside_is_forgotten_and_told() {
    let mut p = Prelude::new();
    let hole = p.m.meta(MetaId(5));
    let (answer, waited) = p.m.aside(|m| {
        crate::judge::type_head_or_none(m, hole)
            .map(|h| h.0)
            .is_err()
    });
    assert!(answer && waited == Some(MetaId(5)));
    assert!(
        crate::judge::type_head_or_none(&mut p.m, p.nat)
            .map(|h| h.0)
            .is_ok(),
        "the match itself has not stopped"
    );
}

#[test]
fn a_records_value_in_a_declared_target_is_a_record_of_places() {
    // section 8's worked example: c2 : (m : ℕ) → E2 (zero , m); the place (1, .1) is bare
    let mut p = Prelude::new();
    let pair = p.pair_ty(p.nat, p.nat);
    let (i, _) = p.m.generic("i", pair);
    let e2 = p.m.declare_data("E2", 0, vec![], vec![i]);
    let (m, m_value) = p.m.generic("m", p.nat);
    let zero = p.zero_value();
    let target = p.m.tuple_value(vec![zero, m_value]);
    p.m.declare_con(e2, "c2", vec![(m, false)], vec![target]);
    let declared = ok(p.m.declared(e2, Span(0)));
    let c2 = &declared.cons[0];
    let (f0, f1) = (p.m.field(p.pair, 0), p.m.field(p.pair, 1));
    let first = c2.at_place(&TargetPlace::index(0).then(TargetStep::Field(f0)));
    assert!(first.bare().is_none() && first.holds.is_some() && first.names.iter().count() == 0);
    let second = c2.at_place(&TargetPlace::index(0).then(TargetStep::Field(f1)));
    assert!(
        second
            .bare()
            .is_some_and(|(k, path)| k == 0 && path.is_empty())
    );
}

#[test]
fn the_witness_of_a_type_and_of_a_value_at_a_type_with_one_element() {
    // 17.3's clients 2 and 3 hand over a TYPE that spells w and does not depend on it
    let mut p = Prelude::new();
    let (to_top, from_top) = (p.m.arrow(p.nat, p.top), p.m.arrow(p.top, p.nat));
    let (_, f) = p.m.outer("f", to_top);
    let (_, g) = p.m.outer("g", from_top);
    let (_, b) = p.m.outer("B", p.type0);
    let n = fresh(p.nat, &mut p);
    let index = g_of_f_of_n(&mut p, f, g, n.value);
    let ty = p.vec_ty(b, index);
    let from = AllStay::of_all(n.var, segment(&[n]));
    let Ok(yes) = ok(judge::type_lives_before(&mut p.m, ty, n.var, BY, &from)) else {
        panic!("Vec B (g (f n)) lives before n")
    };
    let Ok(witnessed) = ok(judge::witness(&mut p.m, yes, Client::Stays)) else {
        panic!("W2")
    };
    assert_eq!(p.m.show(witnessed.witness()), "(Vec B (g ⟨⟩))");
    // a value at ℕ → ⊤, one of 2.6's own examples
    let (x, _) = p.m.generic("x", p.nat);
    let fn_ = ok(p.m.apply(f, n.value));
    let constant = p.m.lam_value(x, fn_);
    let t = Typed {
        value: constant,
        ty: to_top,
    };
    let Ok(yes) = ok(judge::lives_before(&mut p.m, t, n.var, BY, &from)) else {
        panic!("η at ⊤")
    };
    let Ok(witnessed) = ok(judge::witness(&mut p.m, yes, Client::Solution)) else {
        panic!("W2")
    };
    assert_eq!(p.m.show(witnessed.witness()), "(λ _. ⟨⟩)");
}

// ---- the reader

const ZIP_PRELUDE: &str = "
pub data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
pub data Vec (A : Type 0) : ℕ → Type 0 where
  nil  : Vec A zero
  cons : (n : ℕ) → A → Vec A n → Vec A (suc n)
pub data Pr (A B : Type 0) : Type 0 where
  pr : A → B → Pr A B
";

/// harness/terms/fx/B.Zl's hand.antt: zip, written by hand by the rules, and its two clauses.
const ZIP_HAND: &str = "
abbrev pub zip·hand : (A B : Type 0) (n : ℕ) → Vec A n → Vec B n → Vec (Pr A B) n
zip·hand A B n v w = (elim v as (λ y x'. (n° : ℕ) (q : Id ℕ y n°) (w° : Vec B n°) → Vec (Pr A B) n°)
  [ nil ↦ λ n° q w°. J ℕ zero (λ n₁ _. (w₁ : Vec B n₁) → Vec (Pr A B) n₁)
      (λ w₁. (elim w₁ as (λ y _. Id ℕ y zero → Vec (Pr A B) zero)
        [ nil ↦ λ e. ℕ.no_confusion {0} (Vec (Pr A B) zero) zero zero e (λ α. J' (Id ℕ zero zero) ℕ.ap_zero (λ e' _. Vec (Pr A B) zero) nil e α)
        | cons k b u ↦ λ e. ℕ.no_confusion {0} (Vec (Pr A B) zero) (suc k) zero e ]) refl) n° q w°
  | cons m a (t → h) ↦ λ n° q w°. J ℕ (suc m) (λ n₁ _. (w₁ : Vec B n₁) → Vec (Pr A B) n₁)
      (λ w₁. (elim w₁ as (λ y _. Id ℕ y (suc m) → Vec (Pr A B) (suc m))
        [ nil ↦ λ e. ℕ.no_confusion {0} (Vec (Pr A B) (suc m)) zero (suc m) e
        | cons k b u ↦ λ e. ℕ.no_confusion {0} (Vec (Pr A B) (suc m)) (suc k) (suc m) e (λ q₁ α.
            J' (Id ℕ (suc k) (suc m)) (ℕ.ap_suc k m q₁) (λ e' _. Vec (Pr A B) (suc m))
              (J' ℕ m (λ k' _. (b₁ : B) (u₁ : Vec B k') → Vec (Pr A B) (suc m)) (λ b₁ u₁. cons m (pr a b₁) (h m refl u₁)) k q₁ b u) e α) ]) refl) n° q w° ]) n refl w
-- the clauses, stated of the hand-written term
abbrev cl-1 : (A B : Type 0) → Id (Vec (Pr A B) zero) (zip·hand A B zero nil nil) nil
cl-1 A B = refl
abbrev cl-2 : (A B : Type 0) (m : ℕ) (a : A) (t : Vec A m) (b : B) (u : Vec B m) → Id (Vec (Pr A B) (suc m)) (zip·hand A B (suc m) (cons m a t) (cons m b u)) (cons m (pr a b) (zip·hand A B m t u))
cl-2 A B m a t b u = refl
wrong : (A B : Type 0) (m : ℕ) (a : A) (t : Vec A m) (b : B) (u : Vec B m) → Id (Vec (Pr A B) (suc m)) (zip·hand A B (suc m) (cons m a t) (cons m b u)) (cons m (pr a b) (zip·hand A B m t t))
wrong A B m a t b u = refl
";

fn no_serve() -> super::read::Serve {
    std::rc::Rc::new(|_, _, _, _, _| panic!("no call is served in this test"))
}

#[test]
fn a_term_written_by_hand_is_read_and_its_clauses_hold_by_refl() {
    let mut p = super::read::Program::new();
    let mut compile = |_: &mut super::Model, _: &Function<M>| Err("nothing to compile".to_owned());
    p.read(ZIP_PRELUDE, &no_serve(), &mut compile).unwrap();
    // (the last statement is ill typed on purpose where B is not A; the model only compares)
    p.read(ZIP_HAND, &no_serve(), &mut compile).unwrap();
    let said: Vec<(&str, bool)> = p.statements.iter().map(|(n, b)| (n.as_str(), *b)).collect();
    assert_eq!(said, [("cl-1", true), ("cl-2", true), ("wrong", false)]);
}

#[test]
fn clauses_are_read_to_the_crates_own_text() {
    let mut p = super::read::Program::new();
    let mut seen = None;
    let mut compile = |_: &mut super::Model, f: &Function<M>| {
        seen = Some((
            f.explicit,
            f.binders.clone(),
            f.clauses.len(),
            f.clauses[1].calls.len(),
        ));
        Err("stop here".to_owned())
    };
    p.read(ZIP_PRELUDE, &no_serve(), &mut compile).unwrap();
    let src = "
abbrev pub zip : (A B : Type 0) (n : ℕ) → Vec A n → Vec B n → Vec (Pr A B) n
zip A B _ nil nil = nil
zip A B _ (cons m a t) (cons _ b u) = cons m (pr a b) (zip A B m t u)
";
    assert_eq!(
        p.read(src, &no_serve(), &mut compile),
        Err("stop here".to_owned())
    );
    assert_eq!(seen, Some((5, vec![Plicity::Explicit; 5], 2, 1)));
    let f = &p.functions[0].1;
    let Pat::Con { cons, explicit, .. } = &f.clauses[1].explicit[3] else {
        panic!("cons m a t")
    };
    assert!(cons.len() == 1 && explicit.len() == 3);
    let call = &f.clauses[1].calls[0];
    assert!(call.args.len() == 5);
    assert!(
        matches!(call.args[3], crate::text::CallArg::Variable(PatVar(4), 0)),
        "t is the fifth name"
    );
    let Ok(st) = State::initial(&mut p.m, Form::Clauses, f) else {
        panic!("admitted")
    };
    assert_eq!(
        types_of_model(&p.m, &st),
        ["Type0", "Type0", "ℕ", "(Vec A n)", "(Vec B n)"]
    );
}

fn types_of_model(m: &super::Model, st: &State<M>) -> Vec<String> {
    st.delta
        .iter()
        .filter_map(Entry::as_variable)
        .map(|v| m.show(v.bound.ty))
        .collect()
}

#[test]
fn what_is_printed_reads_back_to_what_converts() {
    // the hand's zip, printed as surface text, read again under another name, and held to the first
    let mut p = super::read::Program::new();
    let mut compile = |_: &mut super::Model, _: &Function<M>| Err("nothing to compile".to_owned());
    p.read(ZIP_PRELUDE, &no_serve(), &mut compile).unwrap();
    p.read(ZIP_HAND, &no_serve(), &mut compile).unwrap();
    let hand = p.value("zip·hand").unwrap();
