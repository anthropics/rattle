// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The worked examples of sections 2, 3, 5, 6, 7, 8, 9 and 17, 11.7's equations, Law 2, 7.8's refusals and
//! the stops, on the model: each as the sequence of steps, with what each binds again, and the order of Δ
//! that is left. At the end, three whole functions are compiled through the tree.

use std::rc::Rc;

use super::equations;
use crate::depend;
use crate::deriv::{Outcome, SolvedBy, Step};
use crate::faces;
use crate::judge;
use crate::lower::{self, carry, carry::Family};
use crate::model::prelude::Prelude;
use crate::model::{ConId, M, MetaId, SortId, Span, Val, VarId};
use crate::sem::{Asked, Bound, Hint, Premise, Rule, Sem, Side, Typed};
use crate::state::{
    CaseInHand, Entry, Equation, FieldNow, NodeId, NodeKind, NodeRecord, Recursion, Role, State,
    TargetPlace, Variable,
};
use crate::text::{Form, PatPlace};
use crate::why::{Arose, Ended, Near, Stuck, StuckAt, ValueKind, Why};

fn ok<R>(answer: Result<R, crate::stop::Stop>) -> R {
    answer.unwrap_or_else(|_| panic!("a judgment stopped"))
}

/// A state in the making, as split.rs or rec.rs would hand it over.
struct Bench {
    p: Prelude,
    st: State<M>,
    /// ū, once a case is laid.
    target: Vec<Typed<Val>>,
    /// X at ps, once a case is laid.
    family: Option<Family<M>>,
    /// Δ as it stood when the equations were run, and the steps that were taken.
    start: Vec<Entry<M>>,
    steps: Vec<Step<M>>,
}

impl Bench {
    fn new() -> Bench {
        let p = Prelude::new();
        let st = State::empty(Form::Clauses, p.nat);
        Bench {
            p,
            st,
            target: Vec::new(),
            family: None,
            start: Vec::new(),
            steps: Vec::new(),
        }
    }

    /// A node's record, with nothing in it but its kind.
    fn node(&mut self, kind: NodeKind<M>) -> NodeId {
        self.st.record_node(NodeRecord {
            kind,
            at: Span(7),
            telescope: Vec::new(),
            columns: Vec::new(),
        })
    }

    fn rec_node(&mut self, sort: SortId) -> NodeId {
        self.node(NodeKind::Rec(Recursion {
            sort,
            place: PatPlace::column(0),
            serves: Vec::new(),
            indices: Vec::new(),
            goal: self.st.goal,
            block: None,
            pinned: Vec::new(),
            solved: Vec::new(),
        }))
    }

    fn put(&mut self, bound: Bound<M>, role: Role<M>) -> Val {
        let sort = ok(self.p.m.sort(bound.ty));
        self.st.delta.push(Entry::Variable(Variable {
            bound,
            sort,
            role,
            place: None,
        }));
        bound.value
    }

    /// An entry of Δ, last, under a name. (The model names a binder after another; the primes that
    /// it adds are dropped where a test prints.)
    fn entry(&mut self, name: &str, ty: Val, role: Role<M>) -> Val {
        let (like, _) = self.p.m.generic(name, ty);
        let bound = Bound::fresh(&mut self.p.m, ty, Hint::Like(like));
        self.put(bound, role)
    }

    fn arg(&mut self, name: &str, ty: Val) -> Val {
        self.entry(name, ty, Role::Argument)
    }

    /// 5.2: the fields of the constructor at `position` in `sort`'s declaration, all unsolved; the
    /// case is in hand. The equations follow by [`Bench::against`].
    fn case(&mut self, sort: SortId, position: usize, ps: &[Val]) -> (NodeId, Vec<Val>) {
        let node = self.node(NodeKind::Split);
        let declared = ok(self.p.m.declared(sort, Span(7)));
        let con: ConId = declared.cons[position].con;
        let tele = ok(self.p.m.con_tele(con, &[], ps));
        let (mut values, mut fields) = (Vec::new(), Vec::new());
        for k in 0..tele.fields.len {
            let ty = ok(self.p.m.tele_type(&tele.fields, &values));
            let bound = Bound::fresh(&mut self.p.m, ty, Hint::Field(con, k));
            fields.push(FieldNow::Unsolved(bound.var));
            values.push(self.put(
                bound,
                Role::Field {
                    position: k,
                    path: Vec::new(),
                },
            ));
        }
        self.target = ok(self.p.m.con_target(&tele, &values));
        self.family = Some(Family {
            sort,
            levels: Vec::new(),
            ps: ps.to_vec(),
            level: 0,
            index_levels: vec![0; declared.indices],
            rests_on: declared.rests_on.clone(),
        });
        self.st.case = Some(CaseInHand {
            node,
            declared,
            con: position,
            fields,
            cubes_before: Vec::new(),
            at: Span(7),
        });
        (node, values)
    }

    /// `q̄ : ū ≃ ē` (5.2), with 9.2's carryings where a position is not plain: each q_k has the place (k).
    fn against(&mut self, indices: &[Val]) {
        let node = self.st.case.as_ref().expect("a case is laid").node;
        let family = self.family.take().expect("a case is laid");
        let from: Vec<Val> = self.target.iter().map(|v| v.value).collect();
        let puts = ok(carry::equations(&mut self.p.m, &family, &from, indices));
        for (k, put) in puts.into_iter().enumerate() {
            let equation = Equation {
                ty: put.ty,
                level: 0,
                target: self.target[k],
                scrutinee: Typed {
                    value: indices[k],
                    ty: put.ty,
                },
                place: Some(TargetPlace::index(k)),
                later_fields: Vec::new(),
                index: k,
                put_by: node,
            };
            self.put(put.q, Role::Equation(Box::new(equation)));
        }
    }

    fn equation(
        &mut self,
        put_by: NodeId,
        ty: Val,
        v: Val,
        u: Val,
        place: Option<TargetPlace<M>>,
        index: usize,
    ) {
        let equation = Equation {
            ty,
            level: 0,
            target: Typed { value: v, ty },
            scrutinee: Typed { value: u, ty },
            place,
            later_fields: Vec::new(),
            index,
            put_by,
        };
        let id = self.p.m.id_type(0, ty, v, u);
        let bound = Bound::fresh(&mut self.p.m, id, Hint::Equation);
        self.put(bound, Role::Equation(Box::new(equation)));
    }

    fn show(&self, v: Val) -> String {
        self.p.m.show(v).replace('\'', "")
    }

    fn name(&mut self, x: VarId) -> String {
        let value = self.p.m.var_value(x);
        self.show(value)
    }

    fn names(&mut self, entries: &[Entry<M>]) -> String {
        let names: Vec<String> = entries.iter().map(|e| self.name(e.key())).collect();
        names.join(" ")
    }

    /// A step in a line: its kind, what it solves or opens, and Ξ in brackets.
    fn told(&mut self, step: &Step<M>) -> String {
        match step {
            Step::OneElement(x) => format!("one [{}]", self.names(&x.parts().frame.xi)),
            Step::Record(x) => format!("record [{}]", self.names(&x.parts().frame.xi)),
            Step::Conflict(x) => format!("conflict [{}]", self.names(&x.parts().frame.xi)),
            Step::Cycle(x) => {
                let way: Vec<String> = x
                    .parts()
                    .path
                    .iter()
                    .map(|layer| layer.nth.to_string())
                    .collect();
                let side = x.parts().side;
                let at = self.name(x.parts().x);
                let xi = self.names(&x.parts().frame.xi);
                format!("cycle {at} {side:?} .{} [{xi}]", way.join("."))
            }
            Step::Solution(x) => {
                let x = x.parts();
                let by = match x.by {
                    SolvedBy::Field => "field",
                    SolvedBy::Binder => "binder",
                };
                let j = match x.side {
                    Side::Scrutinee => "J",
                    Side::Target => "J'",
                };
                let (w, a) = (self.name(x.w), self.show(x.witness));
                format!("{by} {w} ≔ {a} by {j} [{}]", self.names(&x.frame.xi))
            }
            Step::Heads(x) => format!("heads [{}]", self.names(&x.parts().frame.xi)),
            Step::Opening(x) => {
                let at = self.name(x.parts().x.var);
                format!("open {at} [{}]", self.names(&x.parts().frame.xi))
            }
        }
    }

    /// Runs the equations. *Yes*: the steps, and Δ with its types. *Refuted*: the steps, and "refuted".
    fn run(&mut self) -> Result<(Vec<String>, String), Box<Stuck<M>>> {
        let st = self.st.clone();
        self.start = st.delta.clone();
        let outcome = match equations(&mut self.p.m, st) {
            Ok(outcome) => outcome,
            Err(Ended::Refused(failed)) => match failed.into_parts().0 {
                Why::Stuck(stuck) => return Err(stuck),
                why => panic!("expected Why::Stuck, but the refusal is {}", why.name()),
            },
            Err(Ended::Stopped(_)) => panic!("a judgment stopped"),
        };
        Ok(match outcome {
            Outcome::Yes { state, steps } => {
                assert!(state.case.is_none() && state.equation_in_hand().is_none());
                let told = steps.iter().map(|step| self.told(step)).collect();
                self.steps = steps;
                let delta: Vec<String> = state
                    .delta
                    .iter()
                    .filter_map(Entry::as_variable)
                    .map(|v| format!("{} : {}", self.show(v.bound.value), self.show(v.bound.ty)))
                    .collect();
                self.st = *state;
                (told, delta.join(" , "))
            }
            Outcome::Refuted { steps } => {
                assert!(steps.last().is_some_and(Step::refutes));
                // the emitting code takes the records as they are
                ok(lower::steps(&mut self.p.m, &steps, None, Span(7)));
                let steps = steps.iter().map(|step| self.told(step)).collect();
                (steps, "refuted".to_owned())
            }
        })
    }

    /// The seam to the emitting code. *rest* is `R`, a variable of Γ, applied to all of the Δ that is
    /// left; the steps' term is wrapped round it and evaluated. Then the unifier is put: `puts`, by the
    /// names that the case's variables had at the start, and `refl` for every equation. Every J and
    /// `no_confusion` computes there, so what is left is `R` at what each entry of Δ has become.
    fn computes(&mut self, puts: &[(&str, Val)]) -> String {
        let (_, mut rest) = self.p.m.outer("R", self.p.nat);
        for entry in &self.st.delta {
            let variable = entry
                .as_variable()
                .expect("the bench puts no cube")
                .bound
                .value;
            rest = ok(self.p.m.apply(rest, variable));
        }
        let rest = ok(self.p.m.quote(rest));
        let steps = std::mem::take(&mut self.steps);
        let term = self.wrapped(&steps, rest);
        let value = ok(self.p.m.eval(&term));
        let mut unifier = Vec::new();
        for entry in &self.start {
            let v = entry.as_variable().expect("the bench puts no cube");
            let name = self.show(v.bound.value);
            if let Role::Equation(e) = &v.role {
                unifier.push((v.bound.var, self.p.m.refl_at(e.ty, e.target.value)));
            } else if let Some((_, value)) = puts.iter().find(|(n, _)| *n == name) {
                unifier.push((v.bound.var, *value));
            }
        }
        let rho = self.p.m.bind(&unifier);
        let value = ok(self.p.m.under(value, &rho));
        self.show_over_the_start(value)
    }

    /// The steps round *rest*, by [`faces::steps`], which with no cube in any Ξ is `lower::steps`.
    fn wrapped(
        &mut self,
        steps: &[Step<M>],
        rest: std::rc::Rc<crate::model::Term>,
    ) -> std::rc::Rc<crate::model::Term> {
        let goal = self.st.goal;
        match faces::steps(
            &mut self.p.m,
            &self.st.label,
            None,
            steps,
            Some((rest, goal)),
            Span(7),
        ) {
            Ok(term) => term,
            Err(_) => panic!("the steps' term was not made"),
        }
    }

    /// The steps' term round `r Δ`, as a value over the Δ of the start.
    fn term(&mut self, r: Val) -> Val {
        let mut rest = r;
        for entry in &self.st.delta {
            let variable = entry
                .as_variable()
                .expect("the bench puts no cube")
                .bound
                .value;
            rest = ok(self.p.m.apply(rest, variable));
        }
        let rest = ok(self.p.m.quote(rest));
        let steps = std::mem::take(&mut self.steps);
        let term = self.wrapped(&steps, rest);
        ok(self.p.m.eval(&term))
    }

    /// Law 2 at a case's equations (1.3, 7.11): the state is run as it stands, and again at σ, which puts
    /// values for variables of Γ. The derivation is to be the same, step for step and Ξ for Ξ, and the
    /// instance's term is to convert with the base's term at σ. It gives back the base's steps, M and M'.
    fn law_2(&mut self, sigma: &[(VarId, Val)]) -> (Vec<String>, Val, Val) {
        let (_, r) = self.p.m.outer("R", self.p.nat);
        let base = self.st.clone();
        let (told, _) = self.admitted();
        let m = self.term(r);
        let m_at_sigma = ok(self.p.m.instance(m, sigma));

        let mut at_sigma = base;
        let rho = Rc::new(self.p.m.bind(sigma));
        ok(at_sigma.through(&mut self.p.m, &rho, 0));
        let goal = at_sigma.goal;
        self.st = at_sigma;
        let (told_at_sigma, _) = self.admitted();
        let m_prime = self.term(r);
        let shape = |steps: &[String]| -> Vec<String> {
            // a step without the solution's value, which is the one thing that σ may change in the print
            let cut = |step: &String| match (step.find('≔'), step.find(" by ")) {
                (Some(from), Some(to)) => format!("{}{}", &step[..from], &step[to..]),
                _ => step.clone(),
            };
            steps.iter().map(cut).collect()
        };
        assert_eq!(shape(&told), shape(&told_at_sigma), "the same derivation");
        assert!(
            ok(judge::converts(&mut self.p.m, m_prime, m_at_sigma, goal)).is_ok(),
            "M' ≡ M[σ]"
        );
        (told, m, m_prime)
    }

    /// A value's print in which only the names that stood in Δ at the start lose their primes. A binder
    /// that a step made differs from the entry that it binds again by a prime alone; left free in the
    /// term, because no λ of the emitted term took it, it keeps its prime here and is seen.
    fn show_over_the_start(&self, v: Val) -> String {
        let start: Vec<String> = self
            .start
            .iter()
            .filter_map(Entry::as_variable)
            .map(|v| self.p.m.show(v.bound.value))
            .collect();
        let (mut out, mut word) = (String::new(), String::new());
        for ch in self.p.m.show(v).chars().chain([' ']) {
            if !" ().".contains(ch) {
                word.push(ch);
                continue;
            }
            if start.contains(&word) {
                word = word.replace('\'', "");
            }
            out.push_str(&word);
            out.push(ch);
            word.clear();
        }
        out.trim_end().to_owned()
    }

    fn admitted(&mut self) -> (Vec<String>, String) {
        self.run().unwrap_or_else(|stuck| {
            panic!("expected no refusal, but got {}", Why::Stuck(stuck).name())
        })
    }

    fn stuck(&mut self) -> Box<Stuck<M>> {
        match self.run() {
            Err(stuck) => stuck,
            Ok((steps, delta)) => panic!("not stuck: {steps:?} ; {delta}"),
        }
    }
}

// ---- section 5's worked example

#[test]
fn tail_nil_is_refuted_by_a_conflict() {
    // k , e₁ : Id ℕ zero (suc k) , b
    let mut b = Bench::new();
    let (_, a) = b.p.m.outer("A", b.p.type0);
    let k = b.arg("k", b.p.nat);
    b.case(b.p.vec, 0, &[a]);
    let suc_k = b.p.suc_value(k);
    b.against(&[suc_k]);
    b.arg("b", b.p.nat);
    let (steps, end) = b.admitted();
    assert_eq!(steps, ["conflict [b]"]);
    assert_eq!(end, "refuted");
}

#[test]
fn tail_cons_goes_by_heads_and_field() {
    // k , m , x , xs , e₁ : Id ℕ (suc m) (suc k) , b
    let mut b = Bench::new();
    let (_, a) = b.p.m.outer("A", b.p.type0);
    let k = b.arg("k", b.p.nat);
    b.case(b.p.vec, 1, &[a]);
    let suc_k = b.p.suc_value(k);
    b.against(&[suc_k]);
    b.arg("b", b.p.nat);
    let (steps, delta) = b.admitted();
    assert_eq!(steps, ["heads [b]", "field m ≔ k by J' [x xs b]"]);
    assert_eq!(delta, "k : ℕ , x : A , xs : (Vec A k) , b : ℕ");
    assert_eq!(b.computes(&[("m", k)]), "((((R k) x) xs) b)");
}

// ---- section 9's worked example

#[test]
fn keep_nil_solves_the_index_and_binds_b_again() {
    // n , b : Fin n , q : Id ℕ zero n ⊢ Fin n
    let mut b = Bench::new();
    let (_, a) = b.p.m.outer("A", b.p.type0);
    let n = b.arg("n", b.p.nat);
    let fin_n = b.p.m.data_value(b.p.fin, vec![], vec![n]);
    b.arg("b", fin_n);
    b.st.goal = fin_n;
    b.case(b.p.vec, 0, &[a]);
    b.against(&[n]);
    let (steps, delta) = b.admitted();
    assert_eq!(steps, ["binder n ≔ zero by J [b]"]);
    assert_eq!(delta, "b : (Fin zero)");
    assert_eq!(b.show(b.st.goal), "(Fin zero)");
    let zero = b.p.zero_value();
    assert_eq!(b.computes(&[("n", zero)]), "(R b)");
}

#[test]
fn keep_cons_leaves_the_block_out() {
    // n , b , m , x , xs , q : Id ℕ (suc m) n: the block is m; the other fields are bound again
    let mut b = Bench::new();
    let (_, a) = b.p.m.outer("A", b.p.type0);
    let n = b.arg("n", b.p.nat);
    let fin_n = b.p.m.data_value(b.p.fin, vec![], vec![n]);
    b.arg("b", fin_n);
    b.st.goal = fin_n;
    b.case(b.p.vec, 1, &[a]);
    b.against(&[n]);
    let (steps, delta) = b.admitted();
    assert_eq!(steps, ["binder n ≔ (suc m) by J [b x xs]"]);
    assert_eq!(delta, "m : ℕ , b : (Fin (suc m)) , x : A , xs : (Vec A m)");
    assert_eq!(b.computes(&[]), "((((R m) b) x) xs)");
}

// ---- section 3's worked example

#[test]
fn zip_cons_solves_the_copy_and_leaves_fields_and_hypothesis_alone() {
    // m , x , xs , h , n° , q : Id ℕ (suc m) n° , w° : Vec B n°
    let mut b = Bench::new();
    let (_, a) = b.p.m.outer("A", b.p.type0);
    let (_, bb) = b.p.m.outer("B", b.p.type0);
    let (node, _) = b.case(b.p.vec, 1, &[a]);
    b.entry("h", b.p.nat, Role::Hypothesis { node, field: 2 });
    let n = b.entry("n", b.p.nat, Role::Copy { node });
    b.against(&[n]);
    let vec_n = b.p.vec_ty(bb, n);
    b.arg("w", vec_n);
    let (steps, delta) = b.admitted();
    assert_eq!(steps, ["binder n ≔ (suc m) by J [w]"]);
    assert_eq!(
        delta,
        "m : ℕ , x : A , xs : (Vec A m) , h : ℕ , w : (Vec B (suc m))"
    );
    assert_eq!(b.computes(&[]), "(((((R m) x) xs) h) w)");
}

// ---- section 7's worked example (the inner split)

#[test]
fn le_trans_inner_split() {
    // M , N , P , hp , c , m , n , p : Le m n , f₁ : Id ℕ (suc m) (suc N) , f₂ : Id ℕ (suc n) c
    let mut b = Bench::new();
    let outer = NodeId(9);
    b.arg("M", b.p.nat);
    let n = b.arg("N", b.p.nat);
    b.arg("P", b.p.nat);
    b.entry(
        "hp",
        b.p.nat,
        Role::Hypothesis {
            node: outer,
            field: 2,
        },
    );
    let c = b.entry("c", b.p.nat, Role::Copy { node: outer });
    b.case(b.p.le, 1, &[]);
    let suc_n = b.p.suc_value(n);
    b.against(&[suc_n, c]);
    let (steps, delta) = b.admitted();
    assert_eq!(
        steps,
        [
            "heads [q]",
            "field m ≔ N by J' [n p q]",
            "binder c ≔ (suc n) by J [p]"
        ]
    );
    assert_eq!(
        delta,
        "M : ℕ , N : ℕ , P : ℕ , hp : ℕ , n : ℕ , p : (Le N n)"
    );
    assert_eq!(b.computes(&[]), "((((((R M) N) P) hp) n) p)");
}

// ---- 7.1: One element

#[test]
fn one_element_discharges_and_solves_nothing() {
    // c : (t : ⊤) → E t, at E s: s , t , q : Id ⊤ t s , b
    let mut b = Bench::new();
    let (i, _) = b.p.m.generic("i", b.p.top);
    let e = b.p.m.declare_data("E", 0, vec![], vec![i]);
    let (t, t_value) = b.p.m.generic("t", b.p.top);
    b.p.m.declare_con(e, "c", vec![(t, false)], vec![t_value]);
    let s = b.arg("s", b.p.top);
    b.case(e, 0, &[]);
    b.against(&[s]);
    b.arg("b", b.p.nat);
    let (steps, delta) = b.admitted();
    assert_eq!(steps, ["one [b]"]);
    assert_eq!(delta, "s : ⊤ , t : ⊤ , b : ℕ");
    assert_eq!(b.computes(&[]), "(((R s) t) b)");
}

// ---- 7.4, the cycle

/// `c : (m : ℕ) → E m (wrap m)`, at `E n n`.
fn same_twice(b: &mut Bench, wrap: impl Fn(&mut Bench, Val) -> Val) {
    let (i, _) = b.p.m.generic("i", b.p.nat);
    let (j, _) = b.p.m.generic("j", b.p.nat);
    let e = b.p.m.declare_data("E", 0, vec![], vec![i, j]);
    let (m, m_value) = b.p.m.generic("m", b.p.nat);
    let second = wrap(b, m_value);
    b.p.m
        .declare_con(e, "c", vec![(m, false)], vec![m_value, second]);
    let n = b.arg("n", b.p.nat);
    b.case(e, 0, &[]);
    b.against(&[n, n]);
    b.arg("b", b.p.nat);
}

#[test]
fn a_cycle_at_a_live_variable_refutes() {
    // n , m , q₁ : Id ℕ m n , q₂ : Id ℕ (suc (suc m)) n , b
    let mut b = Bench::new();
    same_twice(&mut b, |b, m| {
        let one = b.p.suc_value(m);
        b.p.suc_value(one)
    });
    let (steps, end) = b.admitted();
    assert_eq!(
        steps,
        ["field m ≔ n by J' [q b]", "cycle n Scrutinee .0.0 [b]"]
    );
    assert_eq!(end, "refuted");
}

// ---- 17.3's whole match (the witness; section 6's worked example)

#[test]
fn a_solution_that_spells_its_variable_goes_in_as_its_witness() {
    // Γ = f : ℕ → ⊤ , g : ⊤ → ℕ. c : (m : ℕ) → E m m at E n (g (f n)).
    let mut b = Bench::new();
    let (to_top, from_top) = (b.p.m.arrow(b.p.nat, b.p.top), b.p.m.arrow(b.p.top, b.p.nat));
    let (_, f) = b.p.m.outer("f", to_top);
    let (_, g) = b.p.m.outer("g", from_top);
    let (i, _) = b.p.m.generic("i", b.p.nat);
    let (j, _) = b.p.m.generic("j", b.p.nat);
    let e = b.p.m.declare_data("E", 0, vec![], vec![i, j]);
    let (m, m_value) = b.p.m.generic("m", b.p.nat);
    b.p.m
        .declare_con(e, "c", vec![(m, false)], vec![m_value, m_value]);
    let n = b.arg("n", b.p.nat);
    let fn_ = ok(b.p.m.apply(f, n));
    let gfn = ok(b.p.m.apply(g, fn_));
    b.case(e, 0, &[]);
    b.against(&[n, gfn]);
    let (steps, delta) = b.admitted();
    assert_eq!(
        steps,
        ["field m ≔ n by J' [q]", "binder n ≔ (g ⟨⟩) by J' []"]
    );
    assert_eq!(delta, "");
    assert_eq!(b.computes(&[]), "R");
}

// ---- a field on the scrutinee's side; Field passes to Binder

#[test]
fn a_field_on_the_scrutinees_side_is_a_candidate() {
    // c : (m : ℕ) → E (suc m) (suc zero), at E n n
    let mut b = Bench::new();
    let (i, _) = b.p.m.generic("i", b.p.nat);
    let (j, _) = b.p.m.generic("j", b.p.nat);
    let e = b.p.m.declare_data("E", 0, vec![], vec![i, j]);
    let (m, m_value) = b.p.m.generic("m", b.p.nat);
    let suc_m = b.p.suc_value(m_value);
    let zero = b.p.zero_value();
    let one = b.p.suc_value(zero);
    b.p.m
        .declare_con(e, "c", vec![(m, false)], vec![suc_m, one]);
    let n = b.arg("n", b.p.nat);
    b.case(e, 0, &[]);
    b.against(&[n, n]);
    b.arg("b", b.p.nat);
    let (steps, delta) = b.admitted();
    assert_eq!(
        steps,
        [
            "binder n ≔ (suc m) by J [q b]",
            "heads [b]",
            "binder m ≔ zero by J [b]"
        ]
    );
    assert_eq!(delta, "b : ℕ");
    assert_eq!(b.computes(&[]), "(R b)");
}

#[test]
fn a_bare_field_against_a_later_variable_passes_to_binder() {
    // c : (m : ℕ) → E (suc m) m, at E n b: n ≔ suc m leaves m in front of b; then b ≔ m
    let mut b = Bench::new();
    let (i, _) = b.p.m.generic("i", b.p.nat);
    let (j, _) = b.p.m.generic("j", b.p.nat);
    let e = b.p.m.declare_data("E", 0, vec![], vec![i, j]);
    let (m, m_value) = b.p.m.generic("m", b.p.nat);
    let suc_m = b.p.suc_value(m_value);
    b.p.m
        .declare_con(e, "c", vec![(m, false)], vec![suc_m, m_value]);
    let n = b.arg("n", b.p.nat);
    let bb = b.arg("b", b.p.nat);
    b.case(e, 0, &[]);
    b.against(&[n, bb]);
    let (steps, delta) = b.admitted();
    assert_eq!(
        steps,
        ["binder n ≔ (suc m) by J [b q]", "binder b ≔ m by J []"]
    );
    assert_eq!(delta, "m : ℕ");
    assert_eq!(b.computes(&[]), "(R m)");
}

// ---- 6.3: Σ°

/// `L : ℕ → Type 0`, `l0 : (n : ℕ) → L n`.
fn declare_l(b: &mut Bench) -> SortId {
    let (i, _) = b.p.m.generic("i", b.p.nat);
    let l = b.p.m.declare_data("L", 0, vec![], vec![i]);
    let (n, n_value) = b.p.m.generic("k", b.p.nat);
    b.p.m.declare_con(l, "l0", vec![(n, false)], vec![n_value]);
    l
}

#[test]
fn a_bare_field_against_a_copy_goes_to_binder_by_position() {
    // k , c° , q : Id ℕ k c°: c° ≔ k by J
    let mut b = Bench::new();
    let l = declare_l(&mut b);
    let (node, _) = b.case(l, 0, &[]);
    let c = b.entry("c", b.p.nat, Role::Copy { node });
    b.against(&[c]);
    let (steps, delta) = b.admitted();
    assert_eq!(steps, ["binder c ≔ k by J []"]);
    assert_eq!(delta, "k : ℕ");
    assert_eq!(b.computes(&[]), "(R k)");
}

#[test]
fn a_field_over_a_copy_is_solved_with_the_copies_left_out() {
    // k , c° , q : Id ℕ k (suc c°) , z: k ≔ suc c° by J'; c° keeps its place, z is bound again
    let mut b = Bench::new();
    let l = declare_l(&mut b);
    let (node, _) = b.case(l, 0, &[]);
    let c = b.entry("c", b.p.nat, Role::Copy { node });
    let suc_c = b.p.suc_value(c);
    b.against(&[suc_c]);
    b.arg("z", b.p.nat);
    let (steps, delta) = b.admitted();
    assert_eq!(steps, ["field k ≔ (suc c) by J' [z]"]);
    assert_eq!(delta, "c : ℕ , z : ℕ");
    assert_eq!(b.computes(&[]), "((R c) z)");
}

#[test]
fn a_neutral_over_a_copy_is_a_no() {
    // k , c° , q : Id ℕ k (g (suc c°)), g in Γ: read down, the leaf is neutral
    // over a copy, so the base is stuck
    let mut b = Bench::new();
    let endo = b.p.m.arrow(b.p.nat, b.p.nat);
    let (_, g) = b.p.m.outer("g", endo);
    let l = declare_l(&mut b);
    let (node, _) = b.case(l, 0, &[]);
    let c = b.entry("c", b.p.nat, Role::Copy { node });
    let suc_c = b.p.suc_value(c);
    let g_suc_c = ok(b.p.m.apply(g, suc_c));
    b.against(&[g_suc_c]);
    let stuck = b.stuck();
    assert!(matches!(stuck.at, StuckAt::Field { .. }));
    assert!(matches!(stuck.arose, Arose::Split));
    let chosen = stuck.chosen.expect("f was chosen").var;
    assert_eq!(b.name(chosen), "k");
    // with no copy in it the same side lives before k
    let mut b = Bench::new();
    let endo = b.p.m.arrow(b.p.nat, b.p.nat);
    let (_, g) = b.p.m.outer("g", endo);
    let l = declare_l(&mut b);
    let a = b.arg("a", b.p.nat);
    let (node, _) = b.case(l, 0, &[]);
    b.entry("c", b.p.nat, Role::Copy { node });
    let ga = ok(b.p.m.apply(g, a));
    b.against(&[ga]);
    let (steps, delta) = b.admitted();
    assert_eq!(steps, ["field k ≔ (g a) by J' []"]);
    assert_eq!(delta, "a : ℕ , c : ℕ");
}

// ---- 11.7: a `rec` node's equations

#[test]
fn a_rec_nodes_bare_index_solves_the_copy() {
    // y , y' , H , n° , q : Id ℕ y n°: both are live variables, and the later is solved, by J
    let mut b = Bench::new();
    let node = b.rec_node(b.p.vec);
    let y = b.entry("y", b.p.nat, Role::Index { node, position: 0 });
    b.arg("v", b.p.nat);
    b.entry("H", b.p.nat, Role::Below { node });
    let n = b.entry("n", b.p.nat, Role::Copy { node });
    b.equation(node, b.p.nat, y, n, None, 0);
    let (steps, delta) = b.admitted();
    assert_eq!(steps, ["binder n ≔ y by J []"]);
    assert_eq!(delta, "y : ℕ , v : ℕ , H : ℕ");
    assert_eq!(b.computes(&[]), "(((R y) v) H)");
}

#[test]
fn a_rec_nodes_constructor_form_solves_the_index_variable_with_the_copies_left_out() {
    // y , y' : Vec A y , H , n° , q : Id ℕ y (suc n°) , z: y ≔ suc n° by J', which binds y' and H again
    let mut b = Bench::new();
    let (_, a) = b.p.m.outer("A", b.p.type0);
    let node = b.rec_node(b.p.vec);
    let y = b.entry("y", b.p.nat, Role::Index { node, position: 0 });
    let vec_y = b.p.vec_ty(a, y);
    b.arg("v", vec_y);
    b.entry("H", b.p.nat, Role::Below { node });
    let n = b.entry("n", b.p.nat, Role::Copy { node });
    let suc_n = b.p.suc_value(n);
    b.equation(node, b.p.nat, y, suc_n, None, 0);
    b.arg("z", b.p.nat);
    let (steps, delta) = b.admitted();
    assert_eq!(steps, ["binder y ≔ (suc n) by J' [v H z]"]);
    assert_eq!(delta, "n : ℕ , v : (Vec A (suc n)) , H : ℕ , z : ℕ");
    assert_eq!(b.computes(&[]), "((((R n) v) H) z)");
}

// ---- 7.8: the refusals

#[test]
fn heads_at_an_indexed_family_go_if_the_constructor_is_invertible() {
    // Id (Fin (suc k)) (fs k i) (fs k j): 7.3
    let mut b = Bench::new();
    let node = b.node(NodeKind::Split);
    let k = b.arg("k", b.p.nat);
    let fin_k = b.p.m.data_value(b.p.fin, vec![], vec![k]);
    let (i, j) = (b.arg("i", fin_k), b.arg("j", fin_k));
    let suc_k = b.p.suc_value(k);
    let fin = b.p.m.data_value(b.p.fin, vec![], vec![suc_k]);
    let (v, u) = (
        b.p.m.con_value(b.p.fs, vec![k, i]),
        b.p.m.con_value(b.p.fs, vec![k, j]),
    );
    b.equation(node, fin, v, u, None, 0);
    assert_eq!(b.run().ok().expect("two steps").0.len(), 2);
    // Id (Id ℕ k k) refl refl
    let mut b = Bench::new();
    let node = b.node(NodeKind::Split);
    let k = b.arg("k", b.p.nat);
    let (id, refl) = (b.p.m.id_type(0, b.p.nat, k, k), b.p.m.refl_at(b.p.nat, k));
    b.equation(node, id, refl, refl, None, 0);
    let stuck = b.stuck();
    let StuckAt::NoStep {
        target_head,
        scrutinee_head,
        near,
        ..
    } = stuck.at
    else {
        panic!("expected StuckAt::NoStep")
    };
    assert!(target_head == ValueKind::Con && scrutinee_head == ValueKind::Con && near.is_none());
    assert!(stuck.chosen.is_none() && stuck.constructor.is_none());
    // what is near is sought in the second run
    b.p.m.second_run = true;
    let stuck = b.stuck();
    assert!(matches!(
        stuck.at,
        StuckAt::NoStep {
            near: Some(Near::HeadsAtAnIndexedFamily),
            ..
        }
    ));
}

#[test]
fn a_crossing_is_stuck() {
    // w , z , q : Id ℕ (g z) w, g in Γ: the solution needs z, which is bound after w, and hangs on it only through a head of Γ
    let mut b = Bench::new();
    let endo = b.p.m.arrow(b.p.nat, b.p.nat);
    let (_, g) = b.p.m.outer("g", endo);
    let node = b.node(NodeKind::Split);
    let w = b.arg("w", b.p.nat);
    let z = b.arg("z", b.p.nat);
    let gz = ok(b.p.m.apply(g, z));
    b.equation(node, b.p.nat, gz, w, None, 0);
    let stuck = b.stuck();
    assert!(matches!(
        stuck.at,
        StuckAt::BinderCrossing { near: None, .. }
    ));
    let chosen = stuck.chosen.expect("w was chosen").var;
    assert_eq!(b.name(chosen), "w");
}

#[test]
fn no_other_direction_is_tried() {
    // 15.5's text: c , n , y : a pretype over n , e : Id ℕ c n. Both sides are live variables, so Binder
    // takes the later, n; its premise fails at y; c, which could be solved, is not tried
    let mut b = Bench::new();
    let node = b.node(NodeKind::Split);
    let c = b.arg("c", b.p.nat);
    let n = b.arg("n", b.p.nat);
    let fin_n = b.p.m.data_value(b.p.fin, vec![], vec![n]);
    let pre = b.p.m.pretype();
    let over_n = b.p.m.arrow(fin_n, pre);
    b.arg("y", over_n);
    b.equation(node, b.p.nat, c, n, None, 0);
    let stuck = b.stuck();
    let StuckAt::Stays { entry, .. } = stuck.at else {
        panic!("expected StuckAt::Stays")
    };
    assert_eq!(b.name(entry.var), "y");
    let chosen = stuck.chosen.expect("w was chosen").var;
    assert_eq!(b.name(chosen), "n");
}

#[test]
fn one_variable_on_both_sides_is_deletion_which_is_not_taken() {
    let mut b = Bench::new();
    let node = b.node(NodeKind::Split);
    let a = b.arg("a", b.p.nat);
    b.equation(node, b.p.nat, a, a, None, 0);
    let stuck = b.stuck();
    assert!(matches!(
        stuck.at,
        StuckAt::BinderCrossing {
            near: Some(Near::TheSidesAreOne),
            ..
        }
    ));
}

#[test]
fn a_blocks_field_typed_over_w_cannot_be_left_out() {
    // D (n : ℕ) : ℕ → Type 0 ; c : (i : Fin n) → D n (g i). At x : D n n: n , i : Fin n , q : Id ℕ (g i) n
    let mut b = Bench::new();
    let (n0, n0_value) = b.p.m.generic("n", b.p.nat);
    let (i0, _) = b.p.m.generic("i", b.p.nat);
    let d = b.p.m.declare_data("D", 0, vec![n0], vec![i0]);
    let fin_n0 = b.p.m.data_value(b.p.fin, vec![], vec![n0_value]);
    let (f, f_value) = b.p.m.generic("i", fin_n0);
    let to_nat = b.p.m.arrow(fin_n0, b.p.nat);
    let (_, g) = b.p.m.outer("g", to_nat);
    let gi = ok(b.p.m.apply(g, f_value));
    b.p.m.declare_con(d, "c", vec![(f, false)], vec![gi]);
    let n = b.arg("n", b.p.nat);
    b.case(d, 0, &[n]);
    b.against(&[n]);
    let stuck = b.stuck();
    let StuckAt::LeftOut { entry, .. } = stuck.at else {
        panic!("expected StuckAt::LeftOut")
    };
    assert_eq!(b.name(entry.var), "i");
}

#[test]
fn what_stays_over_the_solved_variable_is_stuck() {
    // n , e : Fin n → Pre , q : Id ℕ zero n
    let mut b = Bench::new();
    let node = b.node(NodeKind::Split);
    let n = b.arg("n", b.p.nat);
    let fin_n = b.p.m.data_value(b.p.fin, vec![], vec![n]);
    let pre = b.p.m.pretype();
    let partial = b.p.m.arrow(fin_n, pre);
    b.arg("e", partial);
    let zero = b.p.zero_value();
    b.equation(node, b.p.nat, zero, n, None, 0);
    let stuck = b.stuck();
    let StuckAt::Stays { entry, .. } = stuck.at else {
        panic!("expected StuckAt::Stays")
    };
    assert_eq!(b.name(entry.var), "e");
}

#[test]
fn what_stays_and_does_not_depend_keeps_its_place() {
    // n , z , e : ℕ → Pre , q : Id ℕ zero n: e stays as it is; z is bound again, and so comes to stand after e
    let mut b = Bench::new();
    let node = b.node(NodeKind::Split);
    let n = b.arg("n", b.p.nat);
    b.arg("z", b.p.nat);
    let pre = b.p.m.pretype();
    let partial = b.p.m.arrow(b.p.nat, pre);
    b.arg("e", partial);
    let zero = b.p.zero_value();
    b.equation(node, b.p.nat, zero, n, None, 0);
    let (steps, delta) = b.admitted();
    assert_eq!(steps, ["binder n ≔ zero by J [z]"]);
    assert_eq!(delta, "e : ((_ : ℕ) → Pre) , z : ℕ");
    assert_eq!(b.computes(&[]), "((R e) z)");
}

// ---- 7.2 and 8.2

/// A family with one index, at `index`, and one constructor `c`, whose fields and target `make` gives.
fn family(b: &mut Bench, index: Val, make: impl FnOnce(&mut Bench) -> (Vec<VarId>, Val)) -> SortId {
    let (i, _) = b.p.m.generic("i", index);
    let e = b.p.m.declare_data("E", 0, vec![], vec![i]);
    let (fields, target) = make(b);
    let fields = fields.into_iter().map(|f| (f, false)).collect();
    b.p.m.declare_con(e, "c", fields, vec![target]);
    e
}

#[test]
fn section_8s_worked_example() {
    // c2 : (m : ℕ) → E2 (zero , m) ; r1 p (c2 m) = m. Case: p , m , q : Id (ℕ × ℕ) (zero , m) p
    let mut b = Bench::new();
    let pair = b.p.pair_ty(b.p.nat, b.p.nat);
    let e2 = family(&mut b, pair, |b| {
        let (m, m_value) = b.p.m.generic("m", b.p.nat);
        let zero = b.p.zero_value();
        (vec![m], b.p.m.tuple_value(vec![zero, m_value]))
    });
    let p = b.arg("p", pair);
    let (_, fields) = b.case(e2, 0, &[]);
    b.against(&[p]);
    let (steps, delta) = b.admitted();
    // Binder at the record type: u IS p; the block, m, is left out; p is solved whole, and is not opened.
    assert_eq!(steps, ["binder p ≔ ⟨zero , m⟩ by J []"]);
    assert_eq!(delta, "m : ℕ");
    // at p := (zero , m) the leaf reads m
    let zero = b.p.zero_value();
    let at = b.p.m.tuple_value(vec![zero, fields[0]]);
    assert_eq!(b.computes(&[("p", at)]), "(R m)");
}

#[test]
fn a_record_of_two_fields_goes_field_by_field() {
    // c : (a d : ℕ) → E (a , d), at E (x , y): x , y , a , d , q , k (Ξ = k)
    let mut b = Bench::new();
    let pair = b.p.pair_ty(b.p.nat, b.p.nat);
    let e = family(&mut b, pair, |b| {
        let (a, a_value) = b.p.m.generic("a", b.p.nat);
        let (d, d_value) = b.p.m.generic("d", b.p.nat);
        (vec![a, d], b.p.m.tuple_value(vec![a_value, d_value]))
    });
    let (x, y) = (b.arg("x", b.p.nat), b.arg("y", b.p.nat));
    b.case(e, 0, &[]);
    let xy = b.p.m.tuple_value(vec![x, y]);
    b.against(&[xy]);
    b.arg("k", b.p.nat);
    let (steps, delta) = b.admitted();
    assert_eq!(
        steps,
        [
            "record [k]",
            "field a ≔ x by J' [d q k]",
            "field d ≔ y by J' [k]"
        ]
    );
    assert_eq!(delta, "x : ℕ , y : ℕ , k : ℕ");
    assert_eq!(b.computes(&[]), "(((R x) y) k)");
}

#[test]
fn a_record_of_three_fields_takes_one_field_and_the_rest_twice() {
    // c : (a d e : ℕ) → E (a , d , e), at E (x , y , z): the places of the later parts go by the record's own fields
    let mut b = Bench::new();
    let e = three_fields(&mut b);
    let [x, y, z] = ["x", "y", "z"].map(|name| b.arg(name, b.p.nat));
    b.case(e, 0, &[]);
    let xyz = b.p.m.tuple_value(vec![x, y, z]);
    b.against(&[xyz]);
    let (steps, delta) = b.admitted();
    assert_eq!(
        steps,
        [
            "record []",
            "field a ≔ x by J' [d e q]",
            "record []",
            "field d ≔ y by J' [e q]",
            "field e ≔ z by J' []"
        ]
    );
    assert_eq!(delta, "x : ℕ , y : ℕ , z : ℕ");
    assert_eq!(b.computes(&[]), "(((R x) y) z)");
}

/// c : (a d e : ℕ) → E (a , d , e).
fn three_fields(b: &mut Bench) -> SortId {
    let triple = b.p.m.sigma_value(vec![b.p.nat, b.p.nat, b.p.nat]);
    family(b, triple, |b| {
        let (a, a_value) = b.p.m.generic("a", b.p.nat);
        let (d, d_value) = b.p.m.generic("d", b.p.nat);
        let (e, e_value) = b.p.m.generic("e", b.p.nat);
        let target = b.p.m.tuple_value(vec![a_value, d_value, e_value]);
        (vec![a, d, e], target)
    })
}

#[test]
fn a_variable_against_a_tuple_of_three_fields_is_solved_whole() {
    // The same c, at E t: Binder at the record type, with the block a d e left out
    let mut b = Bench::new();
    let e = three_fields(&mut b);
    let triple = b.p.m.sigma_value(vec![b.p.nat, b.p.nat, b.p.nat]);
    let t = b.arg("t", triple);
    let (_, fields) = b.case(e, 0, &[]);
    b.against(&[t]);
    let (steps, delta) = b.admitted();
    assert_eq!(steps, ["binder t ≔ ⟨a , d , e⟩ by J []"]);
    assert_eq!(delta, "a : ℕ , d : ℕ , e : ℕ");
    let at = b.p.m.tuple_value(fields);
    assert_eq!(b.computes(&[("t", at)]), "(((R a) d) e)");
}

#[test]
fn a_component_of_a_dependent_record_is_solved_once_its_variable_is_opened() {
    // p : (n : ℕ) × Fin n , q : Id ℕ zero (p.0) , k: the later component and k are bound again
    let mut b = Bench::new();
    let (n, n_value) = b.p.m.generic("n", b.p.nat);
    let fin_n = b.p.m.data_value(b.p.fin, vec![], vec![n_value]);
    let (i, _) = b.p.m.generic("i", fin_n);
    let sigma = b.p.m.declare_record("Σ", 0, vec![], vec![n, i]);
    let sigma_ty = b.p.m.record_value(sigma, vec![]);
    let node = b.node(NodeKind::Split);
    let p = b.arg("p", sigma_ty);
    let first = b.p.m.field(sigma, 0);
    let p0 = ok(b.p.m.project(p, first));
    let zero = b.p.zero_value();
    b.equation(node, b.p.nat, zero, p0, None, 0);
    b.arg("k", b.p.nat);
    let (steps, delta) = b.admitted();
    assert_eq!(steps, ["open p [q k]", "binder n ≔ zero by J [i k]"]);
    assert_eq!(delta, "i : (Fin zero) , k : ℕ");
    assert_eq!(b.computes(&[]), "((R p.1) k)");
}

#[test]
fn a_field_at_a_record_type_is_opened_where_a_bare_place_holds_its_component() {
    // c : (m : ℕ × ℕ) → E (m.0), at E zero: m , q : Id ℕ (m.0) zero
    let mut b = Bench::new();
    let nat = b.p.nat;
    let e = family(&mut b, nat, |b| {
        let pair = b.p.pair_ty(b.p.nat, b.p.nat);
        let (m, m_value) = b.p.m.generic("m", pair);
        let first = b.p.m.field(b.p.pair, 0);
        (vec![m], ok(b.p.m.project(m_value, first)))
    });
    b.case(e, 0, &[]);
    let zero = b.p.zero_value();
    b.against(&[zero]);
    let (steps, delta) = b.admitted();
    assert_eq!(steps, ["open m [q]", "field c0 ≔ zero by J' [c1]"]);
    assert_eq!(delta, "c1 : ℕ");
    assert_eq!(b.computes(&[]), "(R m.1)");
}

#[test]
fn a_refusal_in_8_2_says_that_it_arose_at_an_opening() {
    // p , z , q : Id ℕ (g z) (p.0), g in Γ: a crossing, told after the opening, with the component's path
    let mut b = Bench::new();
    let endo = b.p.m.arrow(b.p.nat, b.p.nat);
    let (_, g) = b.p.m.outer("g", endo);
    let pair = b.p.pair_ty(b.p.nat, b.p.nat);
    let node = b.node(NodeKind::Split);
    let p = b.arg("p", pair);
    let z = b.arg("z", b.p.nat);
    let first = b.p.m.field(b.p.pair, 0);
    let p0 = ok(b.p.m.project(p, first));
    let gz = ok(b.p.m.apply(g, z));
    b.equation(node, b.p.nat, gz, p0, None, 0);
    let stuck = b.stuck();
    assert!(matches!(stuck.at, StuckAt::BinderCrossing { .. }));
    assert!(matches!(stuck.arose, Arose::Opening(path) if path == vec![first]));
}

// ---- Law 2 (1.3, 7.11): the base and an instance take the same steps, and M' ≡ M[σ]

#[test]
fn field_fires_on_its_bare_place_at_the_base_and_at_the_instance() {
    // Section 2's worked example: `h a n ≗ k`, k a field at a bare place, h and a in Γ. At
    // h := λ _ n. n the scrutinee's side, *other* at the base, IS n.
    let mut b = Bench::new();
    let endo = b.p.m.arrow(b.p.nat, b.p.nat);
    let binary = b.p.m.arrow(b.p.nat, endo);
    let (h_var, h) = b.p.m.outer("h", binary);
    let (_, a) = b.p.m.outer("a", b.p.nat);
    let l = declare_l(&mut b);
    let n = b.arg("n", b.p.nat);
    b.case(l, 0, &[]);
    let ha = ok(b.p.m.apply(h, a));
    let han = ok(b.p.m.apply(ha, n));
    b.against(&[han]);
    b.arg("z", b.p.nat);
    let (x, _) = b.p.m.generic("x", b.p.nat);
    let (y, y_value) = b.p.m.generic("y", b.p.nat);
    let inner = b.p.m.lam_value(y, y_value);
    let second = b.p.m.lam_value(x, inner);
    let (base, m, m_prime) = b.law_2(&[(h_var, second)]);
    assert_eq!(base, ["field k ≔ ((h a) n) by J' [z]"]);
    // A control on the check itself: at another σ, h := λ _ _. zero, the base's term is a J' at another
    // solution, stuck on the same equation, and M' does not convert with it.
    let (x, _) = b.p.m.generic("x", b.p.nat);
    let (y, _) = b.p.m.generic("y", b.p.nat);
    let zero = b.p.zero_value();
    let inner = b.p.m.lam_value(y, zero);
    let constant = b.p.m.lam_value(x, inner);
    let elsewhere = ok(b.p.m.instance(m, &[(h_var, constant)]));
    assert!(ok(judge::converts(&mut b.p.m, m_prime, elsewhere, b.p.nat)).is_err());
}

#[test]
fn a_field_on_the_targets_side_is_no_candidate_though_the_side_becomes_it() {
    // `E (g : ℕ → ℕ) : ℕ → Type 0`, `c : (m : ℕ) → E g (g m)`, at `E g n`: as
    // declared, at a generic g, the place is not bare, whatever is put for g. At g := id the target's side
    // IS the field m: Field goes by the declared place, and says no; a field on the target's side is no
    // candidate of Binder's: so n is solved, as at the base.
    let mut b = Bench::new();
    let endo = b.p.m.arrow(b.p.nat, b.p.nat);
    let (g0, g0_value) = b.p.m.generic("g", endo);
    let (i, _) = b.p.m.generic("i", b.p.nat);
    let e = b.p.m.declare_data("E", 0, vec![g0], vec![i]);
    let (m, m_value) = b.p.m.generic("m", b.p.nat);
    let gm = ok(b.p.m.apply(g0_value, m_value));
    b.p.m.declare_con(e, "c", vec![(m, false)], vec![gm]);
    let (g_var, g) = b.p.m.outer("g", endo);
    let n = b.arg("n", b.p.nat);
    b.arg("z", b.p.nat);
    b.case(e, 0, &[g]);
    b.against(&[n]);
    let (x, x_value) = b.p.m.generic("x", b.p.nat);
    let id = b.p.m.lam_value(x, x_value);
    let (base, ..) = b.law_2(&[(g_var, id)]);
    assert_eq!(base, ["binder n ≔ (g m) by J [z]"]);
}

// ---- stops: no rule treats *waits* as *none* (2.11); a limit is no refusal of the text's (18.5)

#[test]
fn a_side_that_waits_on_a_metavariable_makes_the_match_wait() {
    let mut b = Bench::new();
    let l = declare_l(&mut b);
    b.case(l, 0, &[]);
    let meta = b.p.m.meta(MetaId(3));
    b.against(&[meta]);
    let st = b.st.clone();
    let Err(Ended::Refused(failed)) = equations(&mut b.p.m, st) else {
        panic!("expected a refusal")
    };
    let Why::WaitsOn { meta, asked, .. } = failed.into_parts().0 else {
        panic!("expected Why::WaitsOn")
    };
    // Refute's guard is the first that names a side's head form at ℕ.
    assert!(meta == MetaId(3) && asked == Asked::new(Rule::Refute, Premise::ValueHead));
}

#[test]
fn a_limit_is_told_as_a_limit() {
    let mut b = Bench::new();
    let l = declare_l(&mut b);
    let n = b.arg("n", b.p.nat);
    b.case(l, 0, &[]);
    b.against(&[n]);
    b.p.m.fuel = 0;
    let st = b.st.clone();
    let Err(Ended::Refused(failed)) = equations(&mut b.p.m, st) else {
        panic!("the limit is met")
    };
    assert!(matches!(failed.into_parts().0, Why::Limit { .. }));
}

// ---- a position that is not plain; no merging

#[test]
fn an_equation_at_a_dependent_index_is_homogeneous_when_it_comes_in_hand() {
    // P : (n : ℕ) → Fin n → Type 0 ; p : (m : ℕ) (j : Fin m) → P m j, at P n i:
    // n , i , m , j , q₁ : Id ℕ m n , q₂ : Id (Fin n) (J ℕ m (λ k _. Fin k) j n q₁) i
    let mut b = Bench::new();
    let (y1, y1_value) = b.p.m.generic("y", b.p.nat);
    let fin_y = b.p.m.data_value(b.p.fin, vec![], vec![y1_value]);
    let (y2, _) = b.p.m.generic("z", fin_y);
    let family = b.p.m.declare_data("P", 0, vec![], vec![y1, y2]);
    let (m, m_value) = b.p.m.generic("m", b.p.nat);
    let fin_m = b.p.m.data_value(b.p.fin, vec![], vec![m_value]);
    let (j, j_value) = b.p.m.generic("j", fin_m);
    b.p.m.declare_con(
        family,
        "p",
        vec![(m, false), (j, false)],
        vec![m_value, j_value],
    );
    let n = b.arg("n", b.p.nat);
    let fin_n = b.p.m.data_value(b.p.fin, vec![], vec![n]);
    let i = b.arg("i", fin_n);
    b.case(family, 0, &[]);
    b.against(&[n, i]);
    let (steps, delta) = b.admitted();
    assert_eq!(steps, ["field m ≔ n by J' [j q]", "field j ≔ i by J' []"]);
    assert_eq!(delta, "n : ℕ , i : (Fin n)");
    assert_eq!(b.computes(&[]), "((R n) i)");
}

#[test]
fn a_place_that_held_a_solved_field_holds_a_solved_field() {
    // E (F : ℕ → Type 0) : (y : ℕ) → F y → F y → Type 0 ; c : (f : ℕ) (m : F (suc f)) → E F (suc f) m m,
    // at E (λ _. ℕ) n (h n) y, h in Γ: y , n , f , m , q₁ , q₂ , q₃
    let mut b = Bench::new();
    let to_type = b.p.m.arrow(b.p.nat, b.p.type0);
    let (ff, ff_value) = b.p.m.generic("F", to_type);
    let (y1, y1_value) = b.p.m.generic("y", b.p.nat);
    let f_y = ok(b.p.m.apply(ff_value, y1_value));
    let (y2, _) = b.p.m.generic("z", f_y);
    let (y3, _) = b.p.m.generic("w", f_y);
    let e = b.p.m.declare_data("E", 0, vec![ff], vec![y1, y2, y3]);
    let (f, f_value) = b.p.m.generic("f", b.p.nat);
    let suc_f = b.p.suc_value(f_value);
    let f_suc_f = ok(b.p.m.apply(ff_value, suc_f));
    let (m, m_value) = b.p.m.generic("m", f_suc_f);
    b.p.m.declare_con(
        e,
        "c",
        vec![(f, false), (m, false)],
        vec![suc_f, m_value, m_value],
    );
    let endo = b.p.m.arrow(b.p.nat, b.p.nat);
    let (_, h) = b.p.m.outer("h", endo);
    let (x, _) = b.p.m.generic("_", b.p.nat);
    let constant = b.p.m.lam_value(x, b.p.nat);
    let y = b.arg("y", b.p.nat);
    let n = b.arg("n", b.p.nat);
    let hn = ok(b.p.m.apply(h, n));
    b.case(e, 0, &[constant]);
    b.against(&[n, hn, y]);
    let (steps, delta) = b.admitted();
    // the third equation's place is bare, and its field is solved: Binder at y, with f left out
    assert_eq!(
        steps,
        [
            "binder n ≔ (suc f) by J [m q q]",
            "field m ≔ (h (suc f)) by J' [q]",
            "binder y ≔ (h (suc f)) by J []"
        ]
    );
    assert_eq!(delta, "f : ℕ");
    assert_eq!(b.computes(&[]), "(R f)");
}

// ---- 3.7: a field that One element has left unsolved is out of later blocks

#[test]
fn a_field_that_one_element_has_left_is_bound_again_by_a_later_binder() {
    // c : (t : ⊤) (m : ℕ) → E t (g t m), at E s n: s , n , t , m , q₁ : Id ⊤ t s , q₂ : Id ℕ (g t m) n
    let mut b = Bench::new();
    let from_nat = b.p.m.arrow(b.p.nat, b.p.nat);
    let binary = b.p.m.arrow(b.p.top, from_nat);
    let (_, g) = b.p.m.outer("g", binary);
    let (i, _) = b.p.m.generic("i", b.p.top);
    let (j, _) = b.p.m.generic("j", b.p.nat);
    let e = b.p.m.declare_data("E", 0, vec![], vec![i, j]);
    let (t, t_value) = b.p.m.generic("t", b.p.top);
    let (m, m_value) = b.p.m.generic("m", b.p.nat);
    let gt = ok(b.p.m.apply(g, t_value));
    let gtm = ok(b.p.m.apply(gt, m_value));
    b.p.m
        .declare_con(e, "c", vec![(t, false), (m, false)], vec![t_value, gtm]);
    let s = b.arg("s", b.p.top);
    let n = b.arg("n", b.p.nat);
    b.case(e, 0, &[]);
    b.against(&[s, n]);
    let (steps, delta) = b.admitted();
    // the declared target names t and m at the second place; t is out of the block, so the J binds it
    // again, and the solution, which spells it, goes in as its witness
    assert_eq!(steps, ["one [q]", "binder n ≔ ((g ⟨⟩) m) by J [t]"]);
    assert_eq!(delta, "s : ⊤ , m : ℕ , t : ⊤");
    assert_eq!(b.computes(&[]), "(((R s) m) t)");
}

// ---- 7.4's search

#[test]
fn a_cycle_is_refuted_though_an_entry_that_stays_is_typed_over_its_variable() {
    // D : ℕ → ℕ → Type 0 ; c : (m : ℕ) → D m m ; f i n d y = elim d [ ] at d : D n (suc n), y a pretype over n:
    // n , m , q₁ : Id ℕ m n , q₂ : Id ℕ m (suc n) , y. Refute's own premise has q in hand, and y's type lives
    // before q; the search's copy wants no premise
    let mut b = Bench::new();
    let (i, _) = b.p.m.generic("i", b.p.nat);
    let (j, _) = b.p.m.generic("j", b.p.nat);
    let d = b.p.m.declare_data("D", 0, vec![], vec![i, j]);
    let (m, m_value) = b.p.m.generic("m", b.p.nat);
    b.p.m
        .declare_con(d, "c", vec![(m, false)], vec![m_value, m_value]);
    let n = b.arg("n", b.p.nat);
    b.case(d, 0, &[]);
    let suc_n = b.p.suc_value(n);
    b.against(&[n, suc_n]);
    let fin_n = b.p.m.data_value(b.p.fin, vec![], vec![n]);
    let pre = b.p.m.pretype();
    let over_n = b.p.m.arrow(fin_n, pre);
    b.arg("y", over_n);
    let (steps, end) = b.admitted();
    assert_eq!(steps, ["field m ≔ n by J' [q]", "cycle n Target .0 []"]);
    assert_eq!(end, "refuted");
}

/// `data T = lf | nd T T | tg ℕ T`.
fn declare_tree(b: &mut Bench) -> (Val, [ConId; 3]) {
    let sort = b.p.m.declare_data("T", 0, vec![], vec![]);
    let ty = b.p.m.data_value(sort, vec![], vec![]);
    let lf = b.p.m.declare_con(sort, "lf", vec![], vec![]);
    let (l, _) = b.p.m.generic("l", ty);
    let (r, _) = b.p.m.generic("r", ty);
    let nd =
        b.p.m
            .declare_con(sort, "nd", vec![(l, false), (r, false)], vec![]);
    let (k, _) = b.p.m.generic("k", b.p.nat);
    let (t, _) = b.p.m.generic("t", ty);
    let tg =
        b.p.m
            .declare_con(sort, "tg", vec![(k, false), (t, false)], vec![]);
    (ty, [lf, nd, tg])
}

#[test]
fn the_search_passes_over_what_lives_before_x() {
    // x ≗ nd (g a) x, g and a in Γ: the sibling lives before x
    let mut b = Bench::new();
    let (ty, [_, nd, _]) = declare_tree(&mut b);
    let into = b.p.m.arrow(b.p.nat, ty);
    let (_, g) = b.p.m.outer("g", into);
    let (_, a) = b.p.m.outer("a", b.p.nat);
    let node = b.node(NodeKind::Split);
    let x = b.arg("x", ty);
    let ga = ok(b.p.m.apply(g, a));
    let t = b.p.m.con_value(nd, vec![ga, x]);
    b.equation(node, ty, t, x, None, 0);
    let (steps, _) = b.admitted();
    assert_eq!(steps, ["cycle x Scrutinee .1 []"]);
}

#[test]
fn a_field_that_is_none_of_the_four_kinds_ends_the_search() {
    // x ≗ nd (g x) x: at g := id the first path would move, so the guard says no; Binder is stuck
    let mut b = Bench::new();
    let (ty, [_, nd, _]) = declare_tree(&mut b);
    let endo = b.p.m.arrow(ty, ty);
    let (_, g) = b.p.m.outer("g", endo);
    let node = b.node(NodeKind::Split);
    let x = b.arg("x", ty);
    let gx = ok(b.p.m.apply(g, x));
    let t = b.p.m.con_value(nd, vec![gx, x]);
    b.equation(node, ty, t, x, None, 0);
    let stuck = b.stuck();
    assert!(matches!(stuck.at, StuckAt::BinderCrossing { .. }));
}

#[test]
fn a_field_that_is_searched_and_holds_nothing_is_followed_by_the_next() {
    // x , z , q : x ≗ nd (tg z lf) x: the first field names z, so it does not live before x; it has a head
    // constructor, and its one recursive field is passed over: nothing found there; the next field IS x
    let mut b = Bench::new();
    let (ty, [lf, nd, tg]) = declare_tree(&mut b);
    let node = b.node(NodeKind::Split);
    let x = b.arg("x", ty);
    let z = b.arg("z", b.p.nat);
    let leaf = b.p.m.con_value(lf, vec![]);
    let tagged = b.p.m.con_value(tg, vec![z, leaf]);
    let t = b.p.m.con_value(nd, vec![tagged, x]);
    b.equation(node, ty, t, x, None, 0);
    let (steps, _) = b.admitted();
    assert_eq!(steps, ["cycle x Scrutinee .1 []"]);
}

// ---- 8.2, further

#[test]
fn an_opening_goes_along_a_path_of_two_and_opens_nothing_off_it() {
    // p : (ℕ × ℕ) × ℕ , q : Id ℕ zero (p.0.1) , k
    let mut b = Bench::new();
    let pair = b.p.pair_ty(b.p.nat, b.p.nat);
    let outer = b.p.pair_ty(pair, b.p.nat);
    let node = b.node(NodeKind::Split);
    let p = b.arg("p", outer);
    let (first, second) = (b.p.m.field(b.p.pair, 0), b.p.m.field(b.p.pair, 1));
    let p0 = ok(b.p.m.project(p, first));
    let p01 = ok(b.p.m.project(p0, second));
    let zero = b.p.zero_value();
    b.equation(node, b.p.nat, zero, p01, None, 0);
    b.arg("k", b.p.nat);
    let (steps, delta) = b.admitted();
    assert_eq!(
        steps,
        [
            "open p [q k]",
            "open c0 [c1 q k]",
            "binder c1 ≔ zero by J [c1 k]"
        ]
    );
    assert_eq!(delta, "c0 : ℕ , c1 : ℕ , k : ℕ");
    assert_eq!(b.computes(&[]), "(((R p.0.0) p.1) k)");
}

/// `D (k : ℕ) : ℕ → Type 0`, `c : (i : Fin k) → D k (g i)`, g in Γ at `Fin k → ℕ`, where k is
/// the declaration's own generic k.
fn a_block_over_the_parameter(b: &mut Bench) -> SortId {
    let (k, k_value) = b.p.m.generic("k", b.p.nat);
    let (y, _) = b.p.m.generic("y", b.p.nat);
    let d = b.p.m.declare_data("D", 0, vec![k], vec![y]);
    let fin_k = b.p.m.data_value(b.p.fin, vec![], vec![k_value]);
    let (i, i_value) = b.p.m.generic("i", fin_k);
    let to_nat = b.p.m.arrow(fin_k, b.p.nat);
    let (_, g) = b.p.m.outer("g", to_nat);
    let gi = ok(b.p.m.apply(g, i_value));
    b.p.m.declare_con(d, "c", vec![(i, false)], vec![gi]);
    d
}

#[test]
fn binders_premises_on_the_block_are_asked_of_p_before_it_is_opened() {
    // x : D (p.0) (p.1): p , i : Fin (p.0) , q : Id ℕ (g i) (p.1). The component p.1 is the one solved; the
    // block's field is typed over p.0. Asked of p, as 8.2, 1 has it, that is a no; asked of the component
    // after the opening it would be a yes
    let mut b = Bench::new();
    let d = a_block_over_the_parameter(&mut b);
    let pair = b.p.pair_ty(b.p.nat, b.p.nat);
    let p = b.arg("p", pair);
    let (first, second) = (b.p.m.field(b.p.pair, 0), b.p.m.field(b.p.pair, 1));
    let (p0, p1) = (ok(b.p.m.project(p, first)), ok(b.p.m.project(p, second)));
    b.case(d, 0, &[p0]);
    b.against(&[p1]);
    let stuck = b.stuck();
    let StuckAt::LeftOut { entry, .. } = stuck.at else {
        panic!("expected StuckAt::LeftOut")
    };
    assert_eq!(b.name(entry.var), "i");
    assert!(matches!(stuck.arose, Arose::Opening(path) if path == vec![second]));
    let chosen = stuck.chosen.expect("p was chosen").var;
    assert_eq!(b.name(chosen), "p");
}

#[test]
fn the_opening_asks_what_stays_under_the_copy_of_all_that_it_binds_again() {
    // p , m , q : Id ℕ (g m) (p.0) , e : a pretype over m. Binder's premise 1 leaves the block, m, out of its
    // copy, and says yes; the opening binds m again, so e would be typed over m's old binder
    let mut b = Bench::new();
    let endo = b.p.m.arrow(b.p.nat, b.p.nat);
    let (_, g) = b.p.m.outer("g", endo);
    let nat = b.p.nat;
    let e = family(&mut b, nat, |b| {
        let (m, m_value) = b.p.m.generic("m", b.p.nat);
        (vec![m], ok(b.p.m.apply(g, m_value)))
    });
    let pair = b.p.pair_ty(b.p.nat, b.p.nat);
    let p = b.arg("p", pair);
    let first = b.p.m.field(b.p.pair, 0);
    let p0 = ok(b.p.m.project(p, first));
    let (_, fields) = b.case(e, 0, &[]);
    b.against(&[p0]);
    let fin_m = b.p.m.data_value(b.p.fin, vec![], vec![fields[0]]);
    let pre = b.p.m.pretype();
    let over_m = b.p.m.arrow(fin_m, pre);
    b.arg("e", over_m);
    let stuck = b.stuck();
    let StuckAt::Stays { entry, .. } = stuck.at else {
        panic!("expected StuckAt::Stays")
    };
    assert_eq!(b.name(entry.var), "e");
    assert!(matches!(stuck.arose, Arose::Opening(_)));
}

#[test]
fn at_a_component_of_a_field_that_fields_other_components_are_bound_again() {
    // 3.7: c : (m : ℕ × ℕ) → E (g m); an equation of the case, at that place, whose scrutinee's side IS m.0:
    // the block would hold m; with m opened and its component solved, the other component is bound again
    let mut b = Bench::new();
    let pair = b.p.pair_ty(b.p.nat, b.p.nat);
    let into = b.p.m.arrow(pair, b.p.nat);
    let (_, g) = b.p.m.outer("g", into);
    let nat = b.p.nat;
    let e = family(&mut b, nat, |b| {
        let pair = b.p.pair_ty(b.p.nat, b.p.nat);
        let (m, m_value) = b.p.m.generic("m", pair);
        (vec![m], ok(b.p.m.apply(g, m_value)))
    });
    let (node, fields) = b.case(e, 0, &[]);
    let first = b.p.m.field(b.p.pair, 0);
    let m0 = ok(b.p.m.project(fields[0], first));
    let zero = b.p.zero_value();
    b.equation(node, b.p.nat, zero, m0, Some(TargetPlace::index(0)), 0);
    let (steps, delta) = b.admitted();
    assert_eq!(steps, ["open m [q]", "binder c0 ≔ zero by J [c1]"]);
    assert_eq!(delta, "c1 : ℕ");
}

#[test]
fn a_rec_nodes_index_at_a_record_type_is_solved_whole() {
    // 11.7: y ≃ (n° , suc m°): y : ℕ × ℕ , v , H , n° , m° , q. Binder at the node's index variable, at the record type, with
    // the node's own Σ° left out: the other side is read down to its leaves, which ARE copies (6.3)
    let mut b = Bench::new();
    let pair = b.p.pair_ty(b.p.nat, b.p.nat);
    let node = b.rec_node(b.p.vec);
    let y = b.entry("y", pair, Role::Index { node, position: 0 });
    b.arg("v", b.p.nat);
    b.entry("H", b.p.nat, Role::Below { node });
    let n = b.entry("n", b.p.nat, Role::Copy { node });
    let m = b.entry("m", b.p.nat, Role::Copy { node });
    let suc_m = b.p.suc_value(m);
    let index = b.p.m.tuple_value(vec![n, suc_m]);
    b.equation(node, pair, y, index, None, 0);
    let (steps, delta) = b.admitted();
    assert_eq!(steps, ["binder y ≔ ⟨n , (suc m)⟩ by J' [v H]"]);
    assert_eq!(delta, "n : ℕ , m : ℕ , v : ℕ , H : ℕ");
}

// ---- 6.3's reading down, further

#[test]
fn the_other_side_is_read_down_through_a_constructor_and_a_record() {
    // W = w (ℕ × ℕ) ; l0 at W: k , c° , q : Id W k (w (c° , zero)): the leaves are a copy and a closed value
    let mut b = Bench::new();
    let pair = b.p.pair_ty(b.p.nat, b.p.nat);
    let sort = b.p.m.declare_data("W", 0, vec![], vec![]);
    let ty = b.p.m.data_value(sort, vec![], vec![]);
    let (f, _) = b.p.m.generic("f", pair);
    let w = b.p.m.declare_con(sort, "w", vec![(f, false)], vec![]);
    let l = family(&mut b, ty, |b| {
        let (k, k_value) = b.p.m.generic("k", ty);
        (vec![k], k_value)
    });
    let (node, _) = b.case(l, 0, &[]);
    let c = b.entry("c", b.p.nat, Role::Copy { node });
    let zero = b.p.zero_value();
    let tuple = b.p.m.tuple_value(vec![c, zero]);
    let side = b.p.m.con_value(w, vec![tuple]);
    b.against(&[side]);
    let (steps, delta) = b.admitted();
    assert_eq!(steps, ["field k ≔ (w ⟨c , zero⟩) by J' []"]);
    assert_eq!(delta, "c : ℕ");
}

#[test]
fn a_whole_side_that_is_a_copy_before_the_field_is_case_2() {
    // c° , k , q : Id ℕ k c°: an earlier step has left the copy in front of the field
    let mut b = Bench::new();
    let l = declare_l(&mut b);
    let node = NodeId(0);
    let c = b.entry("c", b.p.nat, Role::Copy { node });
    let (made, _) = b.case(l, 0, &[]);
    assert!(made == node);
    b.against(&[c]);
    let (steps, delta) = b.admitted();
    assert_eq!(steps, ["field k ≔ c by J' []"]);
    assert_eq!(delta, "c : ℕ");
}

#[test]
fn a_field_against_itself_is_deletion_too() {
    // c : (m : ℕ) → E m m, `ind` at y : E n n with n in the reach: m , n° , q₁ : Id ℕ m n° , q₂ : Id ℕ m n°.
    // n° ≔ m by Binder; then m ≗ m at a bare place: Field, case 2, and no refusal says "declare m before m"
    let mut b = Bench::new();
    let (i, _) = b.p.m.generic("i", b.p.nat);
    let (j, _) = b.p.m.generic("j", b.p.nat);
    let e = b.p.m.declare_data("E", 0, vec![], vec![i, j]);
    let (m, m_value) = b.p.m.generic("m", b.p.nat);
    b.p.m
        .declare_con(e, "c", vec![(m, false)], vec![m_value, m_value]);
    let (node, _) = b.case(e, 0, &[]);
    let n = b.entry("n", b.p.nat, Role::Copy { node });
    b.against(&[n, n]);
    let stuck = b.stuck();
    assert!(matches!(
        stuck.at,
        StuckAt::Field {
            near: Some(Near::TheSidesAreOne),
            ..
        }
    ));
}

#[test]
fn a_cycle_after_a_binder_and_a_field() {
    // X (F : Type 0) (G : Tr → F) : F → Tr → Tr → Type 0 ;
    // c : (m k : Tr) → X F G (G m) k (nd m k), at X F G w x x, F and G in Γ
    let mut b = Bench::new();
    let (ty, [_, nd, _]) = declare_tree(&mut b);
    let (f0, f0_value) = b.p.m.generic("F", b.p.type0);
    let into = b.p.m.arrow(ty, f0_value);
    let (g0, g0_value) = b.p.m.generic("G", into);
    let (y1, _) = b.p.m.generic("y", f0_value);
    let (y2, _) = b.p.m.generic("z", ty);
    let (y3, _) = b.p.m.generic("w", ty);
    let x_sort = b.p.m.declare_data("X", 0, vec![f0, g0], vec![y1, y2, y3]);
    let (m, m_value) = b.p.m.generic("m", ty);
    let (k, k_value) = b.p.m.generic("k", ty);
    let gm = ok(b.p.m.apply(g0_value, m_value));
    let nd_mk = b.p.m.con_value(nd, vec![m_value, k_value]);
    b.p.m.declare_con(
        x_sort,
        "c",
        vec![(m, false), (k, false)],
        vec![gm, k_value, nd_mk],
    );
    let (_, f) = b.p.m.outer("F", b.p.type0);
    let into = b.p.m.arrow(ty, f);
    let (_, g) = b.p.m.outer("G", into);
    let w = b.arg("w", f);
    let x = b.arg("x", ty);
    b.case(x_sort, 0, &[f, g]);
    b.against(&[w, x, x]);
    let (steps, end) = b.admitted();
    assert_eq!(
        steps,
        [
            "binder w ≔ (G m) by J [x k q q]",
            "field k ≔ x by J' [q]",
