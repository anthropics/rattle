





























































































































































































                        "Field: {at_field}; index {index}; {chosen}; over c° and b: {over_both}"
                        let value = m.var_value(w.var);
                        m.show(value).replace('\'', "")
                    )
                    .collect();
                    .collect();
                    .delta
                    .filter_map(Entry::as_variable)
                    .iter()
                    .iter()
                    .map(|layer| layer.nth.to_string())
                    .map(|v| format!("{} : {}", self.show(v.bound.value), self.show(v.bound.ty)))
                    .parts()
                    .path
                    // (toℕ is an abbreviation: its value is an eliminator stuck on b, at the index suc c°)
                    format!(
                    let at_field = matches!(stuck.at, StuckAt::Field { .. });
                    let chosen = stuck.chosen.as_ref().map_or(String::new(), |w| {
                    let index = stuck.equation.index;
                    let other = m.show(stuck.equation.scrutinee.value).replace('\'', "");
                    let over_both = other.contains("(suc c) b)");
                    path: Vec::new(),
                    position: k,
                    Side::Scrutinee => "J",
                    Side::Target => "J'",
                    SolvedBy::Binder => "binder",
                    SolvedBy::Field => "field",
                    ty: put.ty,
                    value: indices[k],
                    });
                (Some(from), Some(to)) => format!("{}{}", &step[..from], &step[to..]),
                (steps, "refuted".to_owned())
                (told, delta.join(" , "))
                .as_variable()
                .as_variable()
                .bound
                .bound
                .expect("the bench puts no cube")
                .expect("the bench puts no cube")
                .value;
                .value;
                // the emitting code takes the records as they are
                _ => step.clone(),
                assert!(state.case.is_none() && state.equation_in_hand().is_none());
                assert!(steps.last().is_some_and(Step::refutes));
                bound,
                continue;
                format!("cycle {at} {side:?} .{} [{xi}]", way.join("."))
                format!("open {at} [{}]", self.names(&x.parts().frame.xi))
                format!("{by} {w} ≔ {a} by {j} [{}]", self.names(&x.frame.xi))
                index: k,
                later_fields: Vec::new(),
                let (w, a) = (self.name(x.w), self.show(x.witness));
                let at = self.name(x.parts().x);
                let at = self.name(x.parts().x.var);
                let by = match x.by {
                let delta: Vec<String> = state
                let j = match x.side {
                let side = x.parts().side;
                let steps = steps.iter().map(|step| self.told(step)).collect();
                let told = steps.iter().map(|step| self.told(step)).collect();
                let way: Vec<String> = x
                let x = x.parts();
                let xi = self.names(&x.parts().frame.xi);
                level: 0,
                ok(lower::steps(&mut self.p.m, &steps, None, Span(7)));
                place: Some(TargetPlace::index(k)),
                put_by: node,
                Role::Field {
                scrutinee: Typed {
                self.st = *state;
                self.steps = steps;
                target: self.target[k],
                ty: put.ty,
                unifier.push((v.bound.var, *value));
                unifier.push((v.bound.var, self.p.m.refl_at(e.ty, e.target.value)));
                why => panic!("expected Why::Stuck, but the refusal is {}", why.name()),
                why => why.name().to_owned(),
                Why::Stuck(stuck) => return Err(stuck),
                Why::Stuck(stuck) => {
                word = word.replace('\'', "");
                word.push(ch);
                }
                },
                },
                };
                };
            "binder c ≔ (suc n) by J [p]"
            "binder c0 ≔ zero by J [c1 q]",
            "binder c1 ≔ (g x) by J []"
            "binder c1 ≔ c1 by J []"
            "binder c1 ≔ zero by J []"
            "binder c1 ≔ zero by J []"
            "binder c1 ≔ zero by J [c1 k]"
            "binder c1 ≔ zero by J [c1]"
            "binder m ≔ zero by J [b]"
            "binder n ≔ (suc f) by J [m q q]",
            "binder n ≔ (suc m) by J [q b]",
            "binder v ≔ p.0 by J' [q]",
            "binder w ≔ (G m) by J [x k q q]",
            "binder y ≔ (h (suc f)) by J []"
            "binder z ≔ c0.0 by J' [q]",
            "binder z ≔ p.0 by J' [q]",
            "binder z ≔ p.0 by J' [q]",
            "cycle x Scrutinee .1 []"
            "field a ≔ (g x) by J' [d q]",
            "field a ≔ (g x) by J' [d q]",
            "field a ≔ (g y) by J' [d q]",
            "field a ≔ x by J' [d e q]",
            "field a ≔ x by J' [d q k]",
            "field a ≔ zero by J' [d e q]",
            "field c0 ≔ zero by J' [c1 q]",
            "field d ≔ (g p.0) by J' [e q]",
            "field d ≔ (g y) by J' []"
            "field d ≔ p.1 by J' []"
            "field d ≔ y by J' []"
            "field d ≔ y by J' [e q]",
            "field d ≔ y by J' [k]"
            "field e ≔ p.1 by J' []"
            "field e ≔ z by J' []"
            "field k ≔ x by J' [q]",
            "field m ≔ (h (suc f)) by J' [q]",
            "field m ≔ N by J' [n p q]",
            "heads [b]",
            "heads [q]",
            "M' ≡ M[σ]"
            "open c0 [c1 q k]",
            "open c0 [c1 q]",
            "open m [q q]",
            "open p [c1 q q]",
            "open p [q k]",
            "open p [q]",
            "open p [q]",
            "open p [q]",
            "open r [z q]",
            "record []",
            "record []",
            "record []",
            "record []",
            "record []",
            "record []",
            "record []",
            "record []",
            "record []",
            "record []",
            "record []",
            "record []",
            "record [k]",
            &mut self.p.m,
            &self.st.label,
            ));
            ..
            ..
            ..
            .collect();
            .declare_con(sort, "c2", vec![(x, false), (y, false)], vec![]);
            .declare_con(sort, "nd", vec![(l, false), (r, false)], vec![]);
            .declare_con(sort, "tg", vec![(k, false), (t, false)], vec![]);
            .filter_map(Entry::as_variable)
            .iter()
            .map(|v| self.p.m.show(v.bound.value))
            .start
            // a step without the solution's value, which is the one thing that σ may change in the print
            at: Span(7),
            at: Span(7),
            block: None,
            bound,
            columns: Vec::new(),
            con: position,
            cubes_before: Vec::new(),
            declared,
            Ended::Refused(failed) => failed.into_parts().0.name().to_owned(),
            Ended::Refused(failed) => match failed.into_parts().0 {
            Ended::Stopped(_) => "a stop".to_owned(),
            Ended::Stopped(_) => "a stop".to_owned(),
            Err(_) => panic!("the steps' term was not made"),
            Err(Ended::Refused(failed)) => match failed.into_parts().0 {
            Err(Ended::Stopped(_)) => panic!("a judgment stopped"),
            Err(stuck) => stuck,
            family: None,
            field: 2,
            fields,
            fields.push(FieldNow::Unsolved(bound.var));
            goal: self.st.goal,
            if !" ().".contains(ch) {
            if let Role::Equation(e) = &v.role {
            if start.contains(&word) {
            index,
            index_levels: vec![0; declared.indices],
            indices: Vec::new(),
            kind,
            later_fields: Vec::new(),
            let bound = Bound::fresh(&mut self.p.m, ty, Hint::Field(con, k));
            let cut = |step: &String| match (step.find('≔'), step.find(" by ")) {
            let equation = Equation {
            let name = self.show(v.bound.value);
            let ty = ok(self.p.m.tele_type(&tele.fields, &values));
            let v = entry.as_variable().expect("the bench puts no cube");
            let variable = entry
            let variable = entry
            level: 0,
            level: 0,
            levels: Vec::new(),
            near: Some(Near::HeadsAtAnIndexedFamily),
            near: Some(Near::TheSidesAreOne),
            near: Some(Near::TheSidesAreOne),
            node,
            node: outer,
            None => b.p.m.data_value(b.p.fin, vec![], vec![p_value]),
            None,
            numeral = b.p.suc_value(numeral);
            Ok((steps, delta)) => panic!("not stuck: {steps:?} ; {delta}"),
            ok(judge::converts(&mut self.p.m, m_prime, m_at_sigma, goal)).is_ok(),
            Ok(outcome) => outcome,
            Ok(term) => term,
            out.push(ch);
            out.push_str(&word);
            Outcome::Refuted { steps } => {
            Outcome::Yes { state, steps } => {
            p,
            panic!("expected no refusal, but got {}", Why::Stuck(stuck).name())
            pinned: Vec::new(),
            place,
            place: None,
            place: PatPlace::column(0),
            ps: ps.to_vec(),
            put_by,
            rest = ok(self.p.m.apply(rest, variable));
            rest = ok(self.p.m.apply(rest, variable));
            rests_on: declared.rests_on.clone(),
            role,
            scrutinee: Typed { value: u, ty },
            self.put(put.q, Role::Equation(Box::new(equation)));
            serves: Vec::new(),
            solved: Vec::new(),
            Some((rest, goal)),
            Some(r) => b.p.m.record_value(*r, vec![p_value]),
            sort,
            sort,
            sort,
            Span(7),
            st,
            start: Vec::new(),
            Step::Conflict(x) => format!("conflict [{}]", self.names(&x.parts().frame.xi)),
            Step::Cycle(x) => {
            Step::Heads(x) => format!("heads [{}]", self.names(&x.parts().frame.xi)),
            Step::OneElement(x) => format!("one [{}]", self.names(&x.parts().frame.xi)),
            Step::Opening(x) => {
            Step::Record(x) => format!("record [{}]", self.names(&x.parts().frame.xi)),
            Step::Solution(x) => {
            steps,
            steps.iter().map(cut).collect()
            steps: Vec::new(),
            target: Typed { value: v, ty },
            target: Vec::new(),
            telescope: Vec::new(),
            ty,
            values.push(self.put(
            vec![numeral, y]
            vec![y, numeral]
            word.clear();
            }
            }
            }
            }
            }
            }
            }
            }
            } else if let Some((_, value)) = puts.iter().find(|(n, _)| *n == name) {
            },
            },
            };
            };
        "c",
        "c",
        "hp",
        "M : ℕ , N : ℕ , P : ℕ , hp : ℕ , n : ℕ , p : (Le N n)"
        "m : ℕ , x : A , xs : (Vec A m) , h : ℕ , w : (Vec B (suc m))"
        "n : ℕ , j : ((_ : (Fin n)) → ℕ) , m : (Fin n) , e : ℕ"
        "no η: two fresh variables never convert"
        "p",
        "{text}"
        &mut self,
        &mut self,
        (node, values)
        (told, m, m_prime)
        (vec![a, d, e], target)
        (vec![a, d], b.p.m.tuple_value(vec![a_value, d_value]))
        (vec![a, d], b.p.m.tuple_value(vec![a_value, d_value]))
        (vec![k], k_value)
        (vec![m], b.p.m.tuple_value(vec![zero, m_value]))
        (vec![m], m_value)
        (vec![m], m_value)
        (vec![m], ok(b.p.m.apply(g, m_value)))
        (vec![m], ok(b.p.m.apply(g, m_value)))
        (vec![m], ok(b.p.m.project(m_value, first)))
        ) {
        );
        + r##"mod _ (A : Type 0) where
        + r##"mod _ (A : Type 0) where
        + ROT_R;
        + ROT_R;
        ..
        .declare_con(d, "c", vec![(m, false)], vec![m_value, m_value]);
        .declare_con(e, "c", vec![(field, false)], vec![target]);
        .declare_con(e, "c", vec![(m, false)], vec![m0, m_value]);
        .declare_con(e, "c", vec![(m, false)], vec![m_value, m_value]);
        .declare_con(e, "c", vec![(m, false)], vec![m_value, m_value]);
        .declare_con(e, "c", vec![(m, false)], vec![m_value, second]);
        .declare_con(e, "c", vec![(m, false)], vec![suc_m, m_value]);
        .declare_con(e, "c", vec![(m, false)], vec![suc_m, one]);
        .declare_con(e, "c", vec![(t, false), (m, false)], vec![t_value, gtm]);
        .declare_con(e, "ep", vec![(c, false), (d, false)], vec![first, c_value]);
        .replace("(INDEX)", second_index)
        .to_owned()
        .to_owned()
        [
        [
        [
        [
        [
        [
        [
        [
        [
        [
        [
        [
        [
        [
        [
        [
        ["binder n ≔ (suc m) by J [b q]", "binder b ≔ m by J []"]
        ["field m ≔ n by J' [q b]", "cycle n Scrutinee .0.0 [b]"]
        ["field m ≔ n by J' [q]", "binder n ≔ (g ⟨⟩) by J' []"]
        ]
        ]
        ]
        ]
        ]
        ]
        ]
        ]
        ]
        ]
        ]
        ]
        ]
        ]
        ]
        ]
        assert!(
        assert_eq!(b.admitted().0.len(), 1);
        assert_eq!(crossing(&(AT_ANY_TYPE.to_owned() + text)), Ok(()), "{text}");
        assert_eq!(shape(&told), shape(&told_at_sigma), "the same derivation");
        b.admitted().0,
        b.equation(node, ty, side, w, None, 0);
        b.p.m
        b.p.m
        b.p.m
        b.p.m.con_value(b.p.fs, vec![k, i]),
        b.p.m.con_value(b.p.fs, vec![k, j]),
        b.p.m.probes - before
        b.p.m.sigma_value(vec![b.p.nat; 64]),
        b.p.m.tuple_value(parts),
        b.p.m.tuple_value(vec![gz, zero])
        b.p.m.tuple_value(vec![suc, z])
        b.p.m.tuple_value(vec![z, gx])
        b.p.m.tuple_value(vec![z, zero])
        b.p.nat,
        b.p.suc_value(one)
        base,
        base,
        base,
        base,
        base,
        Bench {
        bound.value
        compiled(&a_repeated_index_against("(suc b)")),
        could_be,
        crate::tree::compile(m, f).map_err(|ended| match ended {
        crate::tree::compile(m, f).map_err(|ended| match ended {
        crossing(text),
        delta,
        delta,
        delta,
        e,
        Err("Field: true; index 2; d; over c° and b: true".to_owned())
        Err("Stuck.BinderCrossing".to_owned()),
        Err("Stuck.Field".to_owned())
        Err(no) => Err(b.name(no.could_be)),
        family,
        firm(&mut b, bottom),
        for (k, put) in puts.into_iter().enumerate() {
        for _ in 0..400 {
        for ch in self.p.m.show(v).chars().chain([' ']) {
        for entry in &self.st.delta {
        for entry in &self.st.delta {
        for entry in &self.start {
        for k in 0..tele.fields.len {
        index: usize,
        layers.push(b.p.m.declare_record(&format!("R{k}"), 0, vec![p], fields));
        let (_, h) = b.p.m.outer("h", into);
        let (_, mut rest) = self.p.m.outer("R", self.p.nat);
        let (_, r) = self.p.m.outer("R", self.p.nat);
        let (a, a_value) = b.p.m.generic("a", b.p.nat);
        let (a, a_value) = b.p.m.generic("a", b.p.nat);
        let (a, a_value) = b.p.m.generic("a", b.p.nat);
        let (d, d_value) = b.p.m.generic("d", b.p.nat);
        let (d, d_value) = b.p.m.generic("d", b.p.nat);
        let (d, d_value) = b.p.m.generic("d", b.p.nat);
        let (e, e_value) = b.p.m.generic("e", b.p.nat);
        let (first, _) = b.p.m.generic("a", below);
        let (gz, zero) = (ok(b.p.m.apply(g, z)), b.p.zero_value());
        let (k, k_value) = b.p.m.generic("k", ty);
        let (like, _) = self.p.m.generic(name, ty);
        let (m, m_value) = b.p.m.generic("m", b.p.nat);
        let (m, m_value) = b.p.m.generic("m", b.p.nat);
        let (m, m_value) = b.p.m.generic("m", pair);
        let (m, m_value) = b.p.m.generic("m", pair);
        let (m, m_value) = b.p.m.generic("m", pair);
        let (m, m_value) = b.p.m.generic("m", pair);
        let (mut out, mut word) = (String::new(), String::new());
        let (mut values, mut fields) = (Vec::new(), Vec::new());
        let (p, p_value) = b.p.m.generic("p", b.p.nat);
        let (second, _) = b.p.m.generic("b", below);
        let (told, _) = self.admitted();
        let (told_at_sigma, _) = self.admitted();
        let (ty, c2) = declare_c2(&mut b);
        let a = b.arg("a", ty);
        let at = b.p.pair_ty(ty, nat);
        let base = self.st.clone();
        let before = b.p.m.probes;
        let below = match layers.last() {
        let bound = Bound::fresh(&mut self.p.m, id, Hint::Equation);
        let bound = Bound::fresh(&mut self.p.m, ty, Hint::Like(like));
        let con: ConId = declared.cons[position].con;
        let declared = ok(self.p.m.declared(sort, Span(7)));
        let equation = Equation {
        let family = self.family.take().expect("a case is laid");
        let fields = if first {
        let fields = vec![first, second];
        let first = b.p.m.field(b.p.pair, 0);
        let from: Vec<Val> = self.target.iter().map(|v| v.value).collect();
        let goal = at_sigma.goal;
        let goal = self.st.goal;
        let gx = ok(b.p.m.apply(g, x));
        let ha = ok(b.p.m.apply(h, a));
        let id = self.p.m.id_type(0, ty, v, u);
        let into = b.p.m.arrow(ty, b.p.nat);
        let m = self.term(r);
        let m_at_sigma = ok(self.p.m.instance(m, sigma));
        let m_prime = self.term(r);
        let mut at_sigma = base;
        let mut b = Bench::new();
        let mut numeral = b.p.zero_value();
        let mut rest = r;
        let mut unifier = Vec::new();
        let names: Vec<String> = entries.iter().map(|e| self.name(e.key())).collect();
        let node = b.node(NodeKind::Split);
        let node = self.node(NodeKind::Split);
        let node = self.st.case.as_ref().expect("a case is laid").node;
        let one = b.p.suc_value(m);
        let outcome = match equations(&mut self.p.m, st) {
        let p = Prelude::new();
        let p0 = proj(b, p, 0);
        let pair = b.p.pair_ty(b.p.nat, b.p.nat);
        let pair = b.p.pair_ty(b.p.nat, b.p.nat);
        let pair = nat_pair(b);
        let pair = nat_pair(b);
        let puts = ok(carry::equations(&mut self.p.m, &family, &from, indices));
        let rest = ok(self.p.m.quote(rest));
        let rest = ok(self.p.m.quote(rest));
        let rho = Rc::new(self.p.m.bind(sigma));
        let rho = self.p.m.bind(&unifier);
        let shape = |steps: &[String]| -> Vec<String> {
        let side = b.p.m.con_value(c2, fields);
        let sort = ok(self.p.m.sort(bound.ty));
        let st = self.st.clone();
        let st = State::empty(Form::Clauses, p.nat);
        let start: Vec<String> = self
        let steps = std::mem::take(&mut self.steps);
        let steps = std::mem::take(&mut self.steps);
        let suc = b.p.suc_value(p0);
        let t = b.p.m.tuple_value(vec![part, free]);
        let target = b.p.m.tuple_value(vec![a_value, d_value, e_value]);
        let tele = ok(self.p.m.con_tele(con, &[], ps));
        let term = self.wrapped(&steps, rest);
        let term = self.wrapped(&steps, rest);
        let value = ok(self.p.m.eval(&term));
        let value = ok(self.p.m.under(value, &rho));
        let value = self.p.m.var_value(x);
        let w = b.arg("w", ty);
        let y = b.arg("y", b.p.nat);
        let zero = b.p.zero_value();
        let zero = b.p.zero_value();
        match faces::steps(
        match self.run() {
        match step {
        names.join(" ")
        near,
        None => Ok(()),
        Ok(_) => Ok(()),
        ok(at_sigma.through(&mut self.p.m, &rho, 0));
        ok(b.p.m.apply(our_family, zero)),
        ok(b.p.m.apply(outer_family, zero)),
        Ok(match outcome {
        ok(self.p.m.eval(&term))
        out.trim_end().to_owned()
        p.read(text, &serve, &mut compile),
        panic!("expected a refusal")
        panic!("expected a refusal")
        panic!("expected a refusal")
        panic!("expected ASideMayBecomeAVariable")
        panic!("expected StuckAt::LeftOut")
        panic!("expected StuckAt::LeftOut")
        panic!("expected StuckAt::LeftOut")
        panic!("expected StuckAt::LeftOut")
        panic!("expected StuckAt::NoStep")
        panic!("expected StuckAt::Stays")
        panic!("expected StuckAt::Stays")
        panic!("expected StuckAt::Stays")
        panic!("expected Why::WaitsOn")
        panic!("expected Why::WaitsOn")
        panic!("expected Why::WaitsOn")
        panic!("the limit is met")
        part,
        part.map(|part| b.show(part.value)),
        place: Option<TargetPlace<M>>,
        put_by: NodeId,
        r##"data P : Nt → Type 0 where
        r##"data S¹ : Type 0 where
        r##"mod _ (h : Nt → Nt) (R : Nt → Nt → Type 0) (r : (y : Nt) → R (h y) y) where
        rest: std::rc::Rc<crate::model::Term>,
        Role::Hypothesis {
        scrutinee_head,
        self.entry(name, ty, Role::Argument)
        self.family = Some(Family {
        self.node(NodeKind::Rec(Recursion {
        self.p.m.show(v).replace('\'', "")
        self.put(bound, role)
        self.put(bound, Role::Equation(Box::new(equation)));
        self.run().unwrap_or_else(|stuck| {
        self.show(value)
        self.show_over_the_start(value)
        self.st = at_sigma;
        self.st.case = Some(CaseInHand {
        self.st.delta.push(Entry::Variable(Variable {
        self.st.record_node(NodeRecord {
        self.start = st.delta.clone();
        self.target = ok(self.p.m.con_target(&tele, &values));
        shut(b, t, at)
        shut_pair(b, ha, ha)
        side,
        Some("(g p.0)".to_owned())
        Some((name, _)) => Err(format!("`{name}` does not hold by refl")),
        steps,
        steps,
        steps,
        steps,
        steps,
        steps,
        steps,
        steps,
        steps,
        steps,
        steps,
        steps,
        steps,
        steps: &[Step<M>],
        stuck.at,
        stuck.at,
        stuck.at,
        stuck.at,
        StuckAt::BinderCrossing {
        StuckAt::BinderCrossing { near: None, .. }
        StuckAt::Field {
        StuckAt::NoStep {
        target_head,
        ty: Val,
        u: Val,
        v: Val,
        vec![(f, false), (m, false)],
        vec![(m, false), (j, false)],
        vec![(m, false), (k, false)],
        vec![gm, k_value, nd_mk],
        vec![m_value, j_value],
        vec![suc_f, m_value, m_value],
        x_sort,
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
        } else {
        })
        })
        })
        })
        })
        }))
        }));
        });
        });
        },
        };
        };
        };
        };
        };
    (b.p.m.data_value(sort, vec![], vec![]), c2)
    (ty, [lf, nd, tg])
    ) -> std::rc::Rc<crate::model::Term> {
    ) {
    ));
    ));
    ));
    ));
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    // (2.11)
    // (3.7), and nothing is merged (7.5): l, a field of the ENCLOSING case, is bound after n: a crossing. The side hangs on
    // (g (p.0) , p.1), is Z1's side, and is p at g := λ x. x: it goes by Record all the same, at the base and there: its parent chose.
    // (g z , zero), g in Γ: the side names z only beneath a head that σ can change. At g := λ _. zero it lives before p, and p
    // (zero , g (p.0) , … , g (p.0)), of 64 fields: the side is shut by its first part, and the other 63 are not walked
    // 11.7: y ≃ (n° , suc m°): y : ℕ × ℕ , v , H , n° , m° , q. Binder at the node's index variable, at the record type, with
    // 14.4's remedy
    // 15.5's text: c , n , y : a pretype over n , e : Id ℕ c n. Both sides are live variables, so Binder
    // 2.3e's table, row by row. Δ = p : ℕ × ℕ , y : ℕ , k : ℕ → ℕ , u : ⊤ ; g and F in Γ. Each side is (part , g (p.0)). Its second
    // 2.3e, "t is shut". Δ = x : ℕ , p r : ℕ × ℕ , n : (ℕ × ℕ) × (ℕ × ℕ) ; g in Γ
    // 21.2.72b: ep : (c d : ℕ) → EP (d , c) c, at EP p (g (p.0)), g in Γ. p ≔ (d , c) by one J; then c ≗ g d at a bare place,
    // 3.7: c : (m : ℕ × ℕ) → E (g m); an equation of the case, at that place, whose scrutinee's side IS m.0:
    // 7.2a. c : (m : ℕ × ℕ) → E (m.0) m, at E zero p. The first equation opens the field m and solves its first component. The second
    // `E (g : ℕ → ℕ) : ℕ → Type 0`, `c : (m : ℕ) → E g (g m)`, at `E g n`: as
    // a = lc y G hangs on y only while A has more than one element
    // A = ℕ: a has no component, and stands at no record type, at any σ (Head)
    // A = ⊤, or ⊤ × ⊤: a record type with one element: a converts with its copy, so each part is free of it
    // A control on the check itself: at another σ, h := λ _ _. zero, the base's term is a J' at another
    // a data type, a universe
    // a function into, and a record over, an outer type
    // A in Γ. p : A × ℕ , v : A , q : Id (A × ℕ) (v , zero) p. R stops at v, whose type is not firm; but the part v IS an entry after p.
    // A in Γ. w , y , v : A , q : Id ℕ (suc y) w: v is bound again at both ends, also at A := ⊤
    // A of Γ: it can become a record type
    // a pair of variables at outer types is shut, each being a bare variable beneath the top
    // A rec node's y ≃ (g n° , m°), g in Γ: Σ° is left out, the other side is read down, and a neutral over a copy is a no: stuck (6.3)
    // a record: by some field
    // a ≔ suc c° ; b ≔ j° and then d ≔ j°: each other side IS a copy of Σ°, which stands before the field.
    // a ≔ suc c° ; j° ≔ toℕ (suc c°) b ; then, at the third
    // a ≔ suc c°, which puts b, d and the rest after the copies; j° ≔ suc b; then d ≗ suc b: Field, with c° live
    // after the opening it would be a yes
    // again, and the solution, which spells it, goes in as its witness
    // against a side of Γ's making, too: Field's guard reads a place, and no side
    // already; with the value under a constructor of a data type over A it is the reading that stops.)
    // and BEFORE b. 6.3's wider copy is a whole final segment, from c° on, so it takes b too, though b : ℕ is typed
    // and d stands after c: Field's last premise says no. The refusal names p, so that its advice can.
    // and d. 6.3's wider copy takes both: all from c° on. A neutral over a copy is a no (6.3), whatever else it names.
    // any other
    // at a type with no head form only Field and Binder can fire, and at A := Nt × Nt they fire again:
    // at E (λ _. ℕ) n (h n) y, h in Γ: y , n , f , m , q₁ , q₂ , q₃
    // At g := λ _. zero it is the same derivation, and M' ≡ M[σ].
    // at one path: the side IS n.0, by η
    // at p := (zero , m) the leaf reads m
    // at their open ends: no law is owed
    // before q; the search's copy wants no premise
    // Binder at p; the block b is left out, and its type, Fin (p.0), hangs on p itself: premise 2's no is a no at every instance. The
    // Binder at r passes on (the side hangs on y, and is shut), so the crossing arises again at a component, at ℕ
    // Binder at the record type: u IS p; the block, m, is left out; p is solved whole, and is not opened.
    // block's field is typed over p.0. Asked of p, as 8.2, 1 has it, that is a no; asked of the component
    // c : (a d : ℕ) → E (a , d), at E (x , y): x , y , a , d , q , k (Ξ = k)
    // c : (a d e : ℕ) → E (a , d , e), at E (x , y , z): the places of the later parts go by the record's own fields
    // c : (a d e : ℕ) → E (a , d , e), at E (zero , g (p.0) , p.1), g in Γ. The whole side is shut, by zero. The rest of it,
    // c : (m : ℕ × ℕ) → E (m.0), at E zero: m , q : Id ℕ (m.0) zero
    // c : (m : ℕ) → E (suc m) (suc zero), at E n n
    // c : (m : ℕ) → E (suc m) m, at E n b: n ≔ suc m leaves m in front of b; then b ≔ m
    // c : (m : ℕ) → E m m, `ind` at y : E n n with n in the reach: m , n° , q₁ : Id ℕ m n° , q₂ : Id ℕ m n°.
    // c : (m k : Tr) → X F G (G m) k (nd m k), at X F G w x x, F and G in Γ
    // c : (t : ⊤) (m : ℕ) → E t (g t m), at E s n: s , n , t , m , q₁ : Id ⊤ t s , q₂ : Id ℕ (g t m) n
    // c : (t : ⊤) → E t, at E s: s , t , q : Id ⊤ t s , b
    // c at E (g (p.0) , ?3), g in Γ: the side IS no variable, by its first part; whether it is shut hangs on the hole: "No rule
    // C1: the side is an eliminator stuck on As, applied to G
    // c2 : (m : ℕ) → E2 (zero , m) ; r1 p (c2 m) = m. Case: p , m , q : Id (ℕ × ℕ) (zero , m) p
    // c2 N y and c2 y N, N of 400 layers: the part N lives before w, so the reading stops there (2.3c's first row)
    // C2: m's type names l, and is bound again
    // C3: the side is a stuck call over the later argument, which stands in a scrutinee's own spine and in a method
    // candidate of Binder's: so n is solved, as at the base.
    // comp p.0 at ρ = .0: π = ερ, so it names (p, ε)
    // comp p.1 at ρ = .0: π does not end in ρ
    // con
    // constructor, and its one recursive field is passed over: nothing found there; the next field IS x
    // copy, and says yes; the opening binds m again, so e would be typed over m's old binder
    // c° , k , q : Id ℕ k c°: an earlier step has left the copy in front of the field
    // D (n : ℕ) : ℕ → Type 0 ; c : (i : Fin n) → D n (g i). At x : D n n: n , i : Fin n , q : Id ℕ (g i) n
    // D : ℕ → ℕ → Type 0 ; c : (m : ℕ) → D m m ; f i n d y = elim d [ ] at d : D n (suc n), y a pretype over n:
    // D = u; Ξ = a, l and the hypothesis, whose type names w
    // D = z, Ξ is empty
    // d1 : (m : ℕ × ℕ) → D m, at D p (section 8's Open 2): one J', and nothing is opened
    // declared, at a generic g, the place is not bare, whatever is put for g. At g := id the target's side
    // E (F : ℕ → Type 0) : (y : ℕ) → F y → F y → Type 0 ; c : (f : ℕ) (m : F (suc f)) → E F (suc f) m m,
    // E (h : ℕ × ℕ → ℕ × ℕ) : ℕ × ℕ → Type 0 ; c : (m : ℕ × ℕ) → E h (h m), at E (λ x. x) (x , y). The target's side IS the field m; its
    // else each is asked: p is ruled out by g (r.0), which is free of it; r by g (p.0); n by either
    // entry of Δ no instance touches it.
    // f ≔ s n by Field, case 2: D = n, Ξ = the later field
    // G3 : Type 0 ; g3 : (n : ℕ) → (Fin n → ℕ) → ℕ → G3.
    // h := λ _ n. n the scrutinee's side, *other* at the base, IS n.
    // has been left in front, as the block, so p's stands after it, and Field passes to Binder.)
    // Id (Fin (suc k)) (fs k i) (fs k j): 7.3
    // Id (Id ℕ k k) refl refl
    // In the fifth clause's inner case rh : {k : ℕ} → Bal k (suc k) (suc k), at Bal l r n: k ≔ l (Field);
    // index, d ≗ toℕ (suc c°) b: Field, whose other side names c° and b : Fin (suc c°), which stands between c°
    // is solved whole: so the base may not go apart.
    // IS the field m: Field goes by the declared place, and says no; a field on the target's side is no
    // it is no exception of 1.4's. (The bench's own law_2 cannot show it: the model keeps a variable's type as it was declared.)
    // it; but y's type owes nothing to p, so C(p) is p alone, and each part is free of p. y is not in question. Law 2 at g := λ x. x.
    // its instance, where the side IS p
    // its remedy, with the law at h := idn
    // its type has one element: no part
    // k , c° , q : Id ℕ k (g (suc c°)), g in Γ: read down, the leaf is neutral
    // k , c° , q : Id ℕ k (suc c°) , z: k ≔ suc c° by J'; c° keeps its place, z is bound again
    // k , c° , q : Id ℕ k c°: c° ≔ k by J
    // k , e₁ : Id ℕ zero (suc k) , b
    // k , m , x , xs , e₁ : Id ℕ (suc m) (suc k) , b
    // k , w , y , x , q : Id ℕ (k y (?3 x)) w: the reading comes to the part ?3 x, which names x: "No rule treats waits as none"
    // k , w , y : Fin w , q : Id ℕ (k w y) w: D = y, and 6.3's premise says no of it
    // k : A → ℕ , w , y : A , q : Id ℕ (k y) w. With A in Γ the part y may stop counting at A := ⊤: stuck (2.3a). With A an
    // l through a constructor, at every instance: l is left alone where it stands (6.3's third left-out).
    // M , N , P , hp , c , m , n , p : Le m n , f₁ : Id ℕ (suc m) (suc N) , f₂ : Id ℕ (suc n) c
    // m , x , xs , h , n° , q : Id ℕ (suc m) n° , w° : Vec B n°
    // meets 6.3's premise.
    // n , b , m , x , xs , q : Id ℕ (suc m) n: the block is m; the other fields are bound again
    // n , b : Fin n , q : Id ℕ zero n ⊢ Fin n
    // n , e : Fin n → Pre , q : Id ℕ zero n
    // n , i , m , j , q₁ : Id ℕ m n , q₂ : Id (Fin n) (J ℕ m (λ k _. Fin k) j n q₁) i
    // n , m , q₁ : Id ℕ m n , q₂ : Id ℕ (suc (suc m)) n , b
    // n , m , q₁ : Id ℕ m n , q₂ : Id ℕ m (suc n) , y. Refute's own premise has q in hand, and y's type lives
    // n , m : Fin n , i , t , q : Id ℕ (suc i) n , u: D = i; Ξ = m t u, in that order, after i (3.9)
    // n , z , e : ℕ → Pre , q : Id ℕ zero n: e stays as it is; z is bound again, and so comes to stand after e
    // ne k s̄, with an application in s̄
    // ne x s̄, x an axiom
    // no part names anything. A part that lives before the first variable in question is free of each:
    // none: by the head
    // n° ≔ m by Binder; then m ≗ m at a bare place: Field, case 2, and no refusal says "declare m before m"
    // on the other side passes on, and Record takes the equation at the new telescope.
    // one part names p, and a free part lives before p; or does not (Z1's shape)
    // one part names r: only r is in question, and g (p.0) lives before r
    // other side is shut, by b. So Record takes the equation; its first part is p.0 ≗ p.0, which is deletion, and is stuck at ℕ.
    // other, at a record type with a field: its fields, each at ρ.f
    // other, at a universe, with a head form; and with none
    // over a copy, so the base is stuck
    // over no copy: the leaf b does not live before d under it, and is no copy of Σ°.
    // p , m , q : Id ℕ (g m) (p.0) , e : a pretype over m. Binder's premise 1 leaves the block, m, out of its
    // p , y : ℕ × ℕ , q : Id (ℕ × ℕ) (y.0 , g (y.1)) p, g in Γ: the side hangs on y. At g := λ x. x it IS y, the later candidate, and
    // p , z , q : Id (ℕ × ℕ) (suc (p.0) , z) p: R names w. Taken apart, the first part is a crossing at ℕ, which is stuck there.
    // p , z , q : Id (ℕ × ℕ) (z , zero) p. Binder at p: the other side does not live before p. It hangs on z, and it is shut: so
    // p , z , q : Id ℕ (g z) (p.0), g in Γ: a crossing, told after the opening, with the component's path
    // p : (n : ℕ) × Fin n , q : Id ℕ zero (p.0) , k: the later component and k are bound again
    // P : (n : ℕ) → Fin n → Type 0 ; p : (m : ℕ) (j : Fin m) → P m j, at P n i:
    // p : (ℕ × ℕ) × ℕ , q : Id ℕ zero (p.0.1) , k
    // p : ℕ × ℕ , y : ℕ, and c at E (g y , g y), g in Γ. The parts do not live before p, since y stands after
    // p and n are ruled out; no part is free of r
    // part is free, and does not live before p: so the side is shut if and only if the first part is rigid.
    // place is not bare, so Field says no; it is no candidate of Binder's (7.6). The scrutinee's side is shut.
    // r : (ℕ × ℕ) × ℕ , z , q : Id (ℕ × ℕ) (z , zero) (r.0): the component r.0 is the candidate, so r is opened (8.2); then the premise
    // r ≔ suc l; then suc l ≗ n, n the root's first variable. The block of that place is k, which is solved
    // refused at the open end, so no law is owed
    // Refute's guard is the first that names a side's head form at ℕ.
    // Rₖ (p : ℕ) has two fields at Rₖ₋₁ p; R₀'s stand at Fin p. H : Type 0 ; h : (m : ℕ) → R₉ m → ℕ → H.
    // Section 2's worked example: `h a n ≗ k`, k a field at a bare place, h and a in Γ. At
    // sel2 splits its second argument, so y is free in the methods of an eliminator that is stuck on n
    // solution, stuck on the same equation, and M' does not convert with it.
    // stands at a bare place that holds m: neither side is read. (Its parts: zero ≗ p.0 opens p; at the last, m's second component
    // T = K, a variable of Γ: an instance can make it a record, or give it one element.
    // T = K, a variable of Δ: it has no head form, and no η at any instance. m : ℕ → K stands after w.
    // taken field by field, each of its 1,024 leaves would be gone through.
    // takes the later, n; its premise fails at y; c, which could be solved, is not tried
    // the block would hold m; with m opened and its component solved, the other component is bound again
    // the declared target names t and m at the second place; t is out of the block, so the J binds it
    // The eliminator's motive is constantly A, of Γ: its methods stand at a type that is not firm. (T = A too, so 2.3d has said no
    // the equation is taken apart. z ≔ p.0 (the later of two candidates); then p is opened, and its second component solved.
    // the node's own Σ° left out: the other side is read down to its leaves, which ARE copies (6.3)
    // the reach's copies w° and y° stand after the fields; a = s y°
    // The same c, at E t: Binder at the record type, with the block a d e left out
    // the side hangs on As rigidly, under an outer A: one form at every instance, also at A := Unit
    // the third equation's place is bare, and its field is solved: Binder at y, with f left out
    // The toy: K , K' : R , q : Id R K K' , z. R has 32 fields.
    // their types stops at g: until n is found, the copy without them would be ill typed, and is not made. D = n j y whole
    // treats waits as none" (2.11)
    // two parts name one variable at two paths: (n, .0) and (n, .1)
    // two parts name two variables
    // var p, at ρ = ε: it names (p, ε)
    // var y, at ρ = .0
    // w , k , y , x , q : Id ℕ (k y zero) w: ne k: the head and the argument; x is bound again
    // w , k : ℕ → ℕ , q : Id (ℕ → ℕ) (λ x. k (g x)) w, g in Γ: at g := λ x. x the side IS k, by η
    // w , n , e , j : Fin n → ℕ , m : Fin n , q : Id ℕ (j m) w: the side names j and m; their types hang on n; e is bound again
    // w , n , j : Fin (g n) → ℕ , y : Fin (g n) , q : Id C2 (c2 (j y) n) w, g in Γ. j and y are found first, and the reading of
    // w , n , y : R₉ (g n) , q : Id H (h (g n) y n) w, g in Γ. y is found while n is not, so the copy cannot shrink yet: were y
    // w , y , h : Fin (g y) → ℕ , q : Id G3 (g3 (g y) (λ x. h x) y) w, g in Γ. The second field is read at a fresh x : Fin (g y),
    // w , y , x , q : Id ℕ (k y (g x)) w, k before w, g in Γ: D = y; with y left out the side still does not live before w
    // w , z , q : Id ℕ (g z) w, g in Γ: the solution needs z, which is bound after w, and hangs on it only through a head of Γ
    // w , z , q : Id ℕ (suc z) w: the solution needs z, which is bound after w, and hangs on it through a constructor:
    // w : ℕ → ℕ , k , y , q : Id (ℕ → ℕ) (k y) w: T has η (2.3d)
    // W = w (ℕ × ℕ) ; l0 at W: k , c° , q : Id W k (w (c° , zero)): the leaves are a copy and a closed value
    // what is near is sought in the second run
    // while y is still copied: x is copied with it.
    // with no copy in it the same side lives before k
    // With the height as the first index, `Bal h l r`, suc k ≗ n comes first, with k in the block.
    // Without n in the side, n is not in D, and the members' types do not live before w.
    // X (F : Type 0) (G : Tr → F) : F → Tr → Tr → Type 0 ;
    // x , p , and c at E (g x , p.1), g in Γ: the side names p, and g x lives before p: shut. At g := λ x. x the same steps.
    // x , p , q : Id (ℕ × ℕ) (x , zero) (p.0 , p.1): the scrutinee's side IS p (2.3)
    // x , p , z , q : Id (ℕ × ℕ) (z , g x) p, g in Γ: the part g x lives before p, and z hangs. At g := λ x. x the same steps.
    // x , w , y , t , q : Id C2 (c2 y (g x)) w, g in Γ: the part g x lives before w, and is not read.
    // x , z , q : x ≗ nd (tg z lf) x: the first field names z, so it does not live before x; it has a head
    // x : D (p.0) (p.1): p , i : Fin (p.0) , q : Id ℕ (g i) (p.1). The component p.1 is the one solved; the
    // x ≗ nd (g a) x, g and a in Γ: the sibling lives before x
    // x ≗ nd (g x) x: at g := id the first path would move, so the guard says no; Binder is stuck
    // y , y' , H , n° , q : Id ℕ y n°: both are live variables, and the later is solved, by J
    // y , y' : Vec A y , H , n° , q : Id ℕ y (suc n°) , z: y ≔ suc n° by J', which binds y' and H again
    // y is solved, not p: so the base may not go apart.
    // Z1's remedy: x , y , and c at E (g x , y): y, a bare variable beneath the top, is rigid. Law 2 at g := λ x. x.
    // Z1: c at E (g (p.0) , p.1), g in Γ. No side is a candidate. At g := λ x. x the scrutinee's side IS p, which Binder solves whole.
    // Γ = f : ℕ → ⊤ , g : ⊤ → ℕ. c : (m : ℕ) → E m m at E n (g (f n)).
    // Δ = a : A. (h a , h a), h : A → ℕ in Γ, has free parts alone, and neither lives before a.
    // Π from a Kan type: by its codomain
    // Π from 𝕀, from a pretype
    // Σ = (n : ℕ) × Fin n. E (k : Σ) : Σ → Type 0 ; c : (b : Fin (k.0)) → E k (k.0 , b), at E p p: p , b , q : Id Σ (p.0 , b) p.
    // σ keeps the wall, but a face does not: the neighbor's case has no cube, and solves p whole
    /// 5.2: the fields of the constructor at `position` in `sort`'s declaration, all unsolved; the
    /// `no_confusion` computes there, so what is left is `R` at what each entry of Δ has become.
    /// `q̄ : ū ≃ ē` (5.2), with 9.2's carryings where a position is not plain: each q_k has the place (k).
    /// A node's record, with nothing in it but its kind.
    /// A step in a line: its kind, what it solves or opens, and Ξ in brackets.
    /// A value's print in which only the names that stood in Δ at the start lose their primes. A binder
    /// An entry of Δ, last, under a name. (The model names a binder after another; the primes that
    /// case is in hand. The equations follow by [`Bench::against`].
    /// instance's term is to convert with the base's term at σ. It gives back the base's steps, M and M'.
    /// it adds are dropped where a test prints.)
    /// Law 2 at a case's equations (1.3, 7.11): the state is run as it stands, and again at σ, which puts
    /// left; the steps' term is wrapped round it and evaluated. Then the unifier is put: `puts`, by the
    /// names that the case's variables had at the start, and `refl` for every equation. Every J and
    /// Runs the equations. *Yes*: the steps, and Δ with its types. *Refuted*: the steps, and "refuted".
    /// term, because no λ of the emitted term took it, it keeps its prime here and is seen.
    /// that a step made differs from the entry that it binds again by a prime alone; left free in the
    /// The seam to the emitting code. *rest* is `R`, a variable of Γ, applied to all of the Δ that is
    /// The steps round *rest*, by [`faces::steps`], which with no cube in any Ξ is `lower::steps`.
    /// The steps' term round `r Δ`, as a value over the Δ of the start.
    /// values for variables of Γ. The derivation is to be the same, step for step and Ξ for Ξ, and the
    /// X at ps, once a case is laid.
    /// ū, once a case is laid.
    /// Δ as it stood when the equations were run, and the steps that were taken.
    against_an_earlier_variable(&mut b, |b, _, z| {
    against_an_earlier_variable(&mut b, |b, _, z| {
    against_an_earlier_variable(&mut b, |b, _, z| {
    against_an_earlier_variable(&mut b, |b, p, z| {
    answer.unwrap_or_else(|_| panic!("a judgment stopped"))
    assert!(
    assert!(!firm(&mut b, f0) && firm(&mut b, g0));
    assert!(!firm(&mut b, into_outer) && !firm(&mut b, with_outer));
    assert!(!firm(&mut b, line) && !firm(&mut b, from_pre) && !firm(&mut b, pretype));
    assert!(!firm(&mut b, outer) && firm(&mut b, ours));
    assert!(!firm(&mut b, top) && firm(&mut b, mixed) && !firm(&mut b, ones));
    assert!(!matches!(stuck.at, StuckAt::LeftOut { .. }));
    assert!(b.show(stuck.equation.ty) == "ℕ" && matches!(stuck.arose, Arose::Opening(_)));
    assert!(firm(&mut b, endo) && !firm(&mut b, to_top));
    assert!(firm(&mut b, nat) && firm(&mut b, type0));
    assert!(first < 40 && last < 40, "{first} and {last} probes");
    assert!(made == node);
    assert!(matches!(
    assert!(matches!(
    assert!(matches!(
    assert!(matches!(
    assert!(matches!(b.stuck().at, StuckAt::BinderCrossing { .. }));
    assert!(matches!(b.stuck().at, StuckAt::BinderCrossing { .. }));
    assert!(matches!(b.stuck().at, StuckAt::BinderCrossing { .. }));
    assert!(matches!(b.stuck().at, StuckAt::BinderCrossing { .. }));
    assert!(matches!(b.stuck().at, StuckAt::BinderCrossing { .. }));
    assert!(matches!(b.stuck().at, StuckAt::BinderCrossing { .. }));
    assert!(matches!(b.stuck().at, StuckAt::BinderCrossing { .. }));
    assert!(matches!(b.stuck().at, StuckAt::BinderCrossing { .. }));
    assert!(matches!(failed.into_parts().0, Why::Limit { .. }));
    assert!(matches!(stuck.arose, Arose::Opening(_)));
    assert!(matches!(stuck.arose, Arose::Opening(path) if path == vec![first]));
    assert!(matches!(stuck.arose, Arose::Opening(path) if path == vec![second]));
    assert!(matches!(stuck.arose, Arose::Split));
    assert!(matches!(stuck.at, StuckAt::BinderCrossing { .. }));
    assert!(matches!(stuck.at, StuckAt::BinderCrossing { .. }));
    assert!(matches!(stuck.at, StuckAt::BinderCrossing { .. }));
    assert!(matches!(stuck.at, StuckAt::Field { .. }) && !stuck.at_a_record);
    assert!(matches!(stuck.at, StuckAt::Field { .. }));
    assert!(meta == MetaId(3) && asked == Asked::new(Rule::Binder, Premise::OtherSide));
    assert!(meta == MetaId(3) && asked == Asked::new(Rule::Record, Premise::Guard));
    assert!(meta == MetaId(3) && asked == Asked::new(Rule::Refute, Premise::ValueHead));
    assert!(ok(judge::converts(&mut b.p.m, m_prime, elsewhere, b.p.nat)).is_err());
    assert!(probes < 200, "{probes} probes");
    assert!(probes < 40, "{probes} probes");
    assert!(probes < 8, "{probes} probes");
    assert!(side == Side::Scrutinee && b.name(could_be.var) == "p");
    assert!(stuck.chosen.is_none() && stuck.constructor.is_none());
    assert!(target_head == ValueKind::Con && scrutinee_head == ValueKind::Con && near.is_none());
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(b.admitted().0, ["binder p ≔ ⟨x , zero⟩ by J []"]);
    assert_eq!(b.admitted().0, ["binder w ≔ (c2 (j y) n) by J []"]);
    assert_eq!(b.admitted().0, ["binder w ≔ (g3 (g y) h y) by J []"]);
    assert_eq!(b.admitted().0, ["binder w ≔ (k y) by J []"]);
    assert_eq!(b.admitted().0, ["binder w ≔ (m y) by J []"]);
    assert_eq!(b.admitted().0, ["field m ≔ o by J' []"]);
    assert_eq!(b.admitted().0.len(), 1);
    assert_eq!(b.admitted().0[0], "record []");
    assert_eq!(b.computes(&[("m", k)]), "((((R k) x) xs) b)");
    assert_eq!(b.computes(&[("n", suc_i)]), "((((R i) m) t) u)");
    assert_eq!(b.computes(&[("n", zero)]), "(R b)");
    assert_eq!(b.computes(&[("p", at)]), "(R m)");
    assert_eq!(b.computes(&[("t", at)]), "(((R a) d) e)");
    assert_eq!(b.computes(&[("w", suc_z)]), "(R z)");
    assert_eq!(b.computes(&[]), "((((((R M) N) P) hp) n) p)");
    assert_eq!(b.computes(&[]), "(((((R m) x) xs) h) w)");
    assert_eq!(b.computes(&[]), "((((R m) b) x) xs)");
    assert_eq!(b.computes(&[]), "((((R n) v) H) z)");
    assert_eq!(b.computes(&[]), "(((R p.0.0) p.1) k)");
    assert_eq!(b.computes(&[]), "(((R s) m) t)");
    assert_eq!(b.computes(&[]), "(((R s) t) b)");
    assert_eq!(b.computes(&[]), "(((R x) y) k)");
    assert_eq!(b.computes(&[]), "(((R x) y) z)");
    assert_eq!(b.computes(&[]), "(((R y) v) H)");
    assert_eq!(b.computes(&[]), "((R c) z)");
    assert_eq!(b.computes(&[]), "((R e) z)");
    assert_eq!(b.computes(&[]), "((R n) i)");
    assert_eq!(b.computes(&[]), "((R p.1) k)");
    assert_eq!(b.computes(&[]), "(R b)");
    assert_eq!(b.computes(&[]), "(R f)");
    assert_eq!(b.computes(&[]), "(R k)");
    assert_eq!(b.computes(&[]), "(R m)");
    assert_eq!(b.computes(&[]), "(R m.1)");
    assert_eq!(b.computes(&[]), "R");
    assert_eq!(b.name(chosen), "k");
    assert_eq!(b.name(chosen), "n");
    assert_eq!(b.name(chosen), "p");
    assert_eq!(b.name(chosen), "w");
    assert_eq!(b.name(entry.var), "e");
    assert_eq!(b.name(entry.var), "e");
    assert_eq!(b.name(entry.var), "i");
    assert_eq!(b.name(entry.var), "i");
    assert_eq!(b.name(entry.var), "j");
    assert_eq!(b.name(entry.var), "y");
    assert_eq!(b.name(entry.var), "y");
    assert_eq!(b.run().ok().expect("two steps").0.len(), 2);
    assert_eq!(b.show(b.st.goal), "(Fin zero)");
    assert_eq!(b.show(stuck.equation.ty), "ℕ");
    assert_eq!(base, ["binder n ≔ (g m) by J [z]"]);
    assert_eq!(base, ["binder w ≔ (c2 y (g x)) by J [t]"]);
    assert_eq!(base, ["binder w ≔ (suc y) by J [v]"]);
    assert_eq!(base, ["field k ≔ ((h a) n) by J' [z]"]);
    assert_eq!(compiled(&a_repeated_index_against("b")), Ok(()));
    assert_eq!(compiled(&text), Ok(()));
    assert_eq!(compiled(&text), Ok(()));
    assert_eq!(crossing(&(AT_ANY_TYPE.to_owned() + ab1)), Ok(()));
    assert_eq!(crossing(&(AT_ANY_TYPE.to_owned() + ab3)), Ok(()));
    assert_eq!(crossing(&(AT_ANY_TYPE.to_owned() + at_idn)), Ok(()));
    assert_eq!(crossing(&(AT_ANY_TYPE.to_owned() + remedy)), Ok(()));
    assert_eq!(crossing(&(AT_ANY_TYPE.to_owned() + remedy)), Ok(()));
    assert_eq!(crossing(&(AT_ANY_TYPE.to_owned() + text)), refused);
    assert_eq!(crossing(&(AT_ANY_TYPE.to_owned() + z1)), refused);
    assert_eq!(crossing(&text), Ok(()));
    assert_eq!(crossing(c1), Ok(()));
    assert_eq!(crossing(c2), Ok(()));
    assert_eq!(crossing(c3), Ok(()));
    assert_eq!(crossing(f1), Ok(()));
    assert_eq!(crossing(t2), Ok(()));
    assert_eq!(crossing(text), Ok(()));
    assert_eq!(crossing(text), Ok(()));
    assert_eq!(crossing(text), Ok(()));
    assert_eq!(crossing(text), Ok(()));
    assert_eq!(crossing(text), Ok(()));
    assert_eq!(crossing(text), Ok(()));
    assert_eq!(crossing(text), Ok(()));
    assert_eq!(delta, "");
    assert_eq!(delta, "a : ℕ , c : ℕ");
    assert_eq!(delta, "a : ℕ , d : ℕ , e : ℕ");
    assert_eq!(delta, "b : (Fin zero)");
    assert_eq!(delta, "b : ℕ");
    assert_eq!(delta, "c : ℕ , z : ℕ");
    assert_eq!(delta, "c : ℕ");
    assert_eq!(delta, "c : ℕ");
    assert_eq!(delta, "c0 : ℕ , c1 : ℕ , k : ℕ");
    assert_eq!(delta, "c0 : ℕ , c1 : ℕ");
    assert_eq!(delta, "c0 : ℕ");
    assert_eq!(delta, "c1 : ℕ");
    assert_eq!(delta, "c1 : ℕ");
    assert_eq!(delta, "c1 : ℕ");
    assert_eq!(delta, "e : ((_ : ℕ) → Pre) , z : ℕ");
    assert_eq!(delta, "f : ℕ");
    assert_eq!(delta, "i : (Fin zero) , k : ℕ");
    assert_eq!(delta, "i : ℕ , m : (Fin (suc i)) , t : ℕ , u : ℕ");
    assert_eq!(delta, "k : ((_ : ℕ) → ((_ : ℕ) → ℕ)) , y : ℕ , x : ℕ");
    assert_eq!(delta, "k : ℕ , x : A , xs : (Vec A k) , b : ℕ");
    assert_eq!(delta, "k : ℕ");
    assert_eq!(delta, "m : ℕ , b : (Fin (suc m)) , x : A , xs : (Vec A m)");
    assert_eq!(delta, "m : ℕ");
    assert_eq!(delta, "m : ℕ");
    assert_eq!(delta, "n : ℕ , i : (Fin n)");
    assert_eq!(delta, "n : ℕ , m : ℕ , v : ℕ , H : ℕ");
    assert_eq!(delta, "n : ℕ , v : (Vec A (suc n)) , H : ℕ , z : ℕ");
    assert_eq!(delta, "p : ⟪ℕ × ℕ⟫");
    assert_eq!(delta, "s : ⊤ , m : ℕ , t : ⊤");
    assert_eq!(delta, "s : ⊤ , t : ⊤ , b : ℕ");
    assert_eq!(delta, "x : ℕ , y : ℕ , k : ℕ");
    assert_eq!(delta, "x : ℕ , y : ℕ , z : ℕ");
    assert_eq!(delta, "y : ℕ , v : ℕ , H : ℕ");
    assert_eq!(delta, "z : ℕ");
    assert_eq!(delta, "z : ℕ");
    assert_eq!(end, "refuted");
    assert_eq!(end, "refuted");
    assert_eq!(end, "refuted");
    assert_eq!(end, "refuted");
    assert_eq!(shut(&mut b, p, pair), could_be("p"));
    assert_eq!(shut(&mut b, t, ty), Ok(()));
    assert_eq!(shut_pair(&mut b, gp0, gr0), Ok(()));
    assert_eq!(shut_pair(&mut b, gp0, p1), could_be("p"));
    assert_eq!(shut_pair(&mut b, gp0, r1), Ok(()));
    assert_eq!(shut_pair(&mut b, gr0, gr1), could_be("r"));
    assert_eq!(shut_pair(&mut b, gr0, gx), Ok(()));
    assert_eq!(shut_pair(&mut b, gx, p1), Ok(()));
    assert_eq!(shut_pair(&mut b, n00, n01), could_be("n"));
    assert_eq!(shut_pair(&mut b, n00, n11), Ok(()));
    assert_eq!(shut_pair(&mut b, p0, r1), Ok(()));
    assert_eq!(side(&mut b, nat), Ok(()));
    assert_eq!(side(&mut b, outer), could_be("a"));
    assert_eq!(side(&mut b, pair), could_be("a"));
    assert_eq!(side(&mut b, top), Ok(()));
    assert_eq!(side(&mut b, tops), Ok(()));
    assert_eq!(steps, ["binder c ≔ k by J []"]);
    assert_eq!(steps, ["binder L ≔ K by J [z]"]);
    assert_eq!(steps, ["binder n ≔ (suc i) by J [m t u]"]);
    assert_eq!(steps, ["binder n ≔ (suc m) by J [b x xs]"]);
    assert_eq!(steps, ["binder n ≔ (suc m) by J [w]"]);
    assert_eq!(steps, ["binder n ≔ y by J []"]);
    assert_eq!(steps, ["binder n ≔ zero by J [b]"]);
    assert_eq!(steps, ["binder n ≔ zero by J [z]"]);
    assert_eq!(steps, ["binder p ≔ ⟨zero , m⟩ by J []"]);
    assert_eq!(steps, ["binder t ≔ ⟨a , d , e⟩ by J []"]);
    assert_eq!(steps, ["binder w ≔ ((k y) zero) by J [x]"]);
    assert_eq!(steps, ["binder w ≔ (j m) by J [e]"]);
    assert_eq!(steps, ["binder w ≔ (suc z) by J []"]);
    assert_eq!(steps, ["binder w ≔ (suc z) by J' []"]);
    assert_eq!(steps, ["binder y ≔ (suc n) by J' [v H z]"]);
    assert_eq!(steps, ["binder y ≔ ⟨n , (suc m)⟩ by J' [v H]"]);
    assert_eq!(steps, ["conflict [b]"]);
    assert_eq!(steps, ["cycle x Scrutinee .1 []"]);
    assert_eq!(steps, ["cycle x Scrutinee .1 []"]);
    assert_eq!(steps, ["field k ≔ (g a) by J' []"]);
    assert_eq!(steps, ["field k ≔ (suc c) by J' [z]"]);
    assert_eq!(steps, ["field k ≔ (w ⟨c , zero⟩) by J' []"]);
    assert_eq!(steps, ["field k ≔ c by J' []"]);
    assert_eq!(steps, ["field m ≔ n by J' [j q]", "field j ≔ i by J' []"]);
    assert_eq!(steps, ["field m ≔ n by J' [q]", "cycle n Target .0 []"]);
    assert_eq!(steps, ["field m ≔ p by J' []"]);
    assert_eq!(steps, ["heads [b]", "field m ≔ k by J' [x xs b]"]);
    assert_eq!(steps, ["one [b]"]);
    assert_eq!(steps, ["one [q]", "binder n ≔ ((g ⟨⟩) m) by J [t]"]);
    assert_eq!(steps, ["open m [q]", "binder c0 ≔ zero by J [c1]"]);
    assert_eq!(steps, ["open m [q]", "field c0 ≔ zero by J' [c1]"]);
    assert_eq!(steps, ["open p [q k]", "binder n ≔ zero by J [i k]"]);
    assert_eq!(whole, ["p"]);
    assert_eq!(with(&mut b, axiom, nat), Ok(()));
    assert_eq!(with(&mut b, f_p0, type0), could_be("p"));
    assert_eq!(with(&mut b, free, nat), could_be("p"));
    assert_eq!(with(&mut b, free_within, pair), could_be("p"));
    assert_eq!(with(&mut b, k_p0, nat), Ok(()));
    assert_eq!(with(&mut b, nat, type0), Ok(()));
    assert_eq!(with(&mut b, p0, nat), could_be("p"));
    assert_eq!(with(&mut b, p1, nat), Ok(()));
    assert_eq!(with(&mut b, rigid_within, pair), Ok(()));
    assert_eq!(with(&mut b, u, top), could_be("p"));
    assert_eq!(with(&mut b, y, nat), Ok(()));
    assert_eq!(with(&mut b, zero, nat), Ok(()));
    b.against(&[c]);
    b.against(&[c]);
    b.against(&[g_suc_c]);
    b.against(&[ga]);
    b.against(&[han]);
    b.against(&[index]);
    b.against(&[index]);
    b.against(&[index]);
    b.against(&[index]);
    b.against(&[index]);
    b.against(&[index]);
    b.against(&[meta]);
    b.against(&[n, bb]);
    b.against(&[n, gfn]);
    b.against(&[n, hn, y]);
    b.against(&[n, i]);
    b.against(&[n, n]);
    b.against(&[n, n]);
    b.against(&[n, n]);
    b.against(&[n, suc_n]);
    b.against(&[n]);
    b.against(&[n]);
    b.against(&[n]);
    b.against(&[n]);
    b.against(&[n]);
    b.against(&[n]);
    b.against(&[o]);
    b.against(&[p, gp0]);
    b.against(&[p0]);
    b.against(&[p1]);
    b.against(&[p]);
    b.against(&[p]);
    b.against(&[p]);
    b.against(&[s, n]);
    b.against(&[s]);
    b.against(&[side]);
    b.against(&[suc_c]);
    b.against(&[suc_k]);
    b.against(&[suc_k]);
    b.against(&[suc_n, c]);
    b.against(&[t]);
    b.against(&[w, x, x]);
    b.against(&[xy]);
    b.against(&[xy]);
    b.against(&[xyz]);
    b.against(&[zero, p]);
    b.against(&[zero]);
    b.arg("b", b.p.nat);
    b.arg("b", b.p.nat);
    b.arg("b", b.p.nat);
    b.arg("b", b.p.nat);
    b.arg("b", b.p.nat);
    b.arg("b", fin_n);
    b.arg("b", fin_n);
    b.arg("e", b.p.nat);
    b.arg("e", over_m);
    b.arg("e", partial);
    b.arg("e", partial);
    b.arg("k", b.p.nat);
    b.arg("k", b.p.nat);
    b.arg("k", b.p.nat);
    b.arg("M", b.p.nat);
    b.arg("m", fin_n);
    b.arg("P", b.p.nat);
    b.arg("p", pair);
    b.arg("t", b.p.nat);
    b.arg("t", b.p.nat);
    b.arg("u", b.p.nat);
    b.arg("v", a);
    b.arg("v", b.p.nat);
    b.arg("v", b.p.nat);
    b.arg("v", vec_y);
    b.arg("w", vec_n);
    b.arg("x", b.p.nat);
    b.arg("y", over_n);
    b.arg("y", over_n);
    b.arg("z", b.p.nat);
    b.arg("z", b.p.nat);
    b.arg("z", b.p.nat);
    b.arg("z", b.p.nat);
    b.arg("z", b.p.nat);
    b.arg("z", b.p.nat);
    b.case(b.p.le, 1, &[]);
    b.case(b.p.vec, 0, &[a]);
    b.case(b.p.vec, 0, &[a]);
    b.case(b.p.vec, 1, &[a]);
    b.case(b.p.vec, 1, &[a]);
    b.case(d, 0, &[]);
    b.case(d, 0, &[]);
    b.case(d, 0, &[]);
    b.case(d, 0, &[n]);
    b.case(d, 0, &[p0]);
    b.case(e, 0, &[]);
    b.case(e, 0, &[]);
    b.case(e, 0, &[]);
    b.case(e, 0, &[]);
    b.case(e, 0, &[]);
    b.case(e, 0, &[]);
    b.case(e, 0, &[]);
    b.case(e, 0, &[]);
    b.case(e, 0, &[]);
    b.case(e, 0, &[]);
    b.case(e, 0, &[]);
    b.case(e, 0, &[]);
    b.case(e, 0, &[]);
    b.case(e, 0, &[]);
    b.case(e, 0, &[]);
    b.case(e, 0, &[]);
    b.case(e, 0, &[]);
    b.case(e, 0, &[constant]);
    b.case(e, 0, &[g]);
    b.case(e, 0, &[id]);
    b.case(e, 0, &[p]);
    b.case(family, 0, &[]);
    b.case(l, 0, &[]);
    b.case(l, 0, &[]);
    b.case(l, 0, &[]);
    b.case(x_sort, 0, &[f, g]);
    b.entry(
    b.entry("c", b.p.nat, Role::Copy { node });
    b.entry("H", b.p.nat, Role::Below { node });
    b.entry("H", b.p.nat, Role::Below { node });
    b.entry("H", b.p.nat, Role::Below { node });
    b.entry("h", b.p.nat, Role::Hypothesis { node, field: 2 });
    b.equation(node, b.p.nat, a, a, None, 0);
    b.equation(node, b.p.nat, c, n, None, 0);
    b.equation(node, b.p.nat, gz, p0, None, 0);
    b.equation(node, b.p.nat, gz, w, None, 0);
    b.equation(node, b.p.nat, side, w, None, 0);
    b.equation(node, b.p.nat, side, w, None, 0);
    b.equation(node, b.p.nat, side, w, None, 0);
    b.equation(node, b.p.nat, side, w, None, 0);
    b.equation(node, b.p.nat, side, w, None, 0);
    b.equation(node, b.p.nat, side, w, None, 0);
    b.equation(node, b.p.nat, side, w, None, 0);
    b.equation(node, b.p.nat, side, w, None, 0);
    b.equation(node, b.p.nat, suc_i, n, None, 0);
    b.equation(node, b.p.nat, suc_y, w, None, 0);
    b.equation(node, b.p.nat, suc_z, w, None, 0);
    b.equation(node, b.p.nat, w, suc_z, None, 0);
    b.equation(node, b.p.nat, y, n, None, 0);
    b.equation(node, b.p.nat, y, suc_n, None, 0);
    b.equation(node, b.p.nat, zero, m0, Some(TargetPlace::index(0)), 0);
    b.equation(node, b.p.nat, zero, n, None, 0);
    b.equation(node, b.p.nat, zero, n, None, 0);
    b.equation(node, b.p.nat, zero, p0, None, 0);
    b.equation(node, b.p.nat, zero, p01, None, 0);
    b.equation(node, endo, side, w, None, 0);
    b.equation(node, endo, side, w, None, 0);
    b.equation(node, fin, v, u, None, 0);
    b.equation(node, id, refl, refl, None, 0);
    b.equation(node, pair, side, p, None, 0);
    b.equation(node, pair, side, p, None, 0);
    b.equation(node, pair, side, r0, None, 0);
    b.equation(node, pair, side, spelled, None, 0);
    b.equation(node, pair, y, index, None, 0);
    b.equation(node, pair, y, index, None, 0);
    b.equation(node, ty, side, p, None, 0);
    b.equation(node, ty, side, w, None, 0);
    b.equation(node, ty, side, w, None, 0);
    b.equation(node, ty, side, w, None, 0);
    b.equation(node, ty, side, w, None, 0);
    b.equation(node, ty, side, w, None, 0);
    b.equation(node, ty, side, w, None, 0);
    b.equation(node, ty, t, x, None, 0);
    b.equation(node, ty, t, x, None, 0);
    b.equation(node, ty, t, x, None, 0);
    b.equation(node, wide, k, l, None, 0);
    b.p.m
    b.p.m
    b.p.m
    b.p.m
    b.p.m
    b.p.m
    b.p.m
    b.p.m
    b.p.m
    b.p.m
    b.p.m.arrow(b.p.nat, endo)
    b.p.m.declare_con(
    b.p.m.declare_con(
    b.p.m.declare_con(
    b.p.m.declare_con(d, "c", vec![(f, false)], vec![gi]);
    b.p.m.declare_con(d, "c", vec![(i, false)], vec![gi]);
    b.p.m.declare_con(e, "c", fields, vec![target]);
    b.p.m.declare_con(e, "c", vec![(m, false)], vec![gm]);
    b.p.m.declare_con(e, "c", vec![(m, false)], vec![hm]);
    b.p.m.declare_con(e, "c", vec![(t, false)], vec![t_value]);
    b.p.m.declare_con(l, "l0", vec![(n, false)], vec![n_value]);
    b.p.m.fuel = 0;
    b.p.m.lam_value(x, x_value)
    b.p.m.outer(name, endo)
    b.p.m.pi_value(n, cod)
    b.p.m.second_run = true;
    b.p.pair_ty(b.p.nat, b.p.nat)
    b.st.goal = fin_n;
    b.st.goal = fin_n;
    c : (x : A) (y : B) → E (x , y)
    CaseInHand, Entry, Equation, FieldNow, NodeId, NodeKind, NodeRecord, Recursion, Role, State,
    compiled(&(CROSSINGS.to_owned() + text))
    d
    e
    else {
    else {
    Err(x.to_owned())
    family(b, pair, |b| {
    family(b, triple, |b| {
    family: Option<Family<M>>,
    fn admitted(&mut self) -> (Vec<String>, String) {
    fn against(&mut self, indices: &[Val]) {
    fn arg(&mut self, name: &str, ty: Val) -> Val {
    fn case(&mut self, sort: SortId, position: usize, ps: &[Val]) -> (NodeId, Vec<Val>) {
    fn computes(&mut self, puts: &[(&str, Val)]) -> String {
    fn entry(&mut self, name: &str, ty: Val, role: Role<M>) -> Val {
    fn equation(
    fn law_2(&mut self, sigma: &[(VarId, Val)]) -> (Vec<String>, Val, Val) {
    fn name(&mut self, x: VarId) -> String {
    fn names(&mut self, entries: &[Entry<M>]) -> String {
    fn new() -> Bench {
    fn node(&mut self, kind: NodeKind<M>) -> NodeId {
    fn put(&mut self, bound: Bound<M>, role: Role<M>) -> Val {
    fn rec_node(&mut self, sort: SortId) -> NodeId {
    fn run(&mut self) -> Result<(Vec<String>, String), Box<Stuck<M>>> {
    fn show(&self, v: Val) -> String {
    fn show_over_the_start(&self, v: Val) -> String {
    fn stuck(&mut self) -> Box<Stuck<M>> {
    fn term(&mut self, r: Val) -> Val {
    fn told(&mut self, step: &Step<M>) -> String {
    fn wrapped(
    for k in 0..10 {
    for text in [two_variables, against_an_outer_side, a_bare_field] {
    l
    let (_, a) = b.p.m.outer("a", b.p.nat);
    let (_, a) = b.p.m.outer("a", b.p.nat);
    let (_, a) = b.p.m.outer("A", b.p.type0);
    let (_, a) = b.p.m.outer("A", b.p.type0);
    let (_, a) = b.p.m.outer("A", b.p.type0);
    let (_, a) = b.p.m.outer("A", b.p.type0);
    let (_, a) = b.p.m.outer("A", b.p.type0);
    let (_, a) = b.p.m.outer("A", b.p.type0);
    let (_, a) = b.p.m.outer("A", b.p.type0);
    let (_, a) = b.p.m.outer("A", b.p.type0);
    let (_, bb) = b.p.m.outer("B", b.p.type0);
    let (_, f) = b.p.m.outer("F", b.p.type0);
    let (_, f) = b.p.m.outer("f", to_top);
    let (_, ff) = b.p.m.outer("F", to_type);
    let (_, fields) = b.case(e, 0, &[]);
    let (_, fields) = b.case(e, 0, &[]);
    let (_, fields) = b.case(e2, 0, &[]);
    let (_, g) = b.p.m.outer("g", binary);
    let (_, g) = b.p.m.outer("g", endo);
    let (_, g) = b.p.m.outer("g", endo);
    let (_, g) = b.p.m.outer("g", endo);
    let (_, g) = b.p.m.outer("g", endo);
    let (_, g) = b.p.m.outer("g", endo);
    let (_, g) = b.p.m.outer("g", endo);
    let (_, g) = b.p.m.outer("g", endo);
    let (_, g) = b.p.m.outer("g", endo);
    let (_, g) = b.p.m.outer("g", endo);
    let (_, g) = b.p.m.outer("g", endo);
    let (_, g) = b.p.m.outer("g", endo);
    let (_, g) = b.p.m.outer("g", endo);
    let (_, g) = b.p.m.outer("g", from_top);
    let (_, g) = b.p.m.outer("G", into);
    let (_, g) = b.p.m.outer("g", into);
    let (_, g) = b.p.m.outer("g", into);
    let (_, g) = b.p.m.outer("g", to_nat);
    let (_, g) = b.p.m.outer("g", to_nat);
    let (_, g) = outer_endo(&mut b, "g");
    let (_, g) = outer_endo(&mut b, "g");
    let (_, g) = outer_endo(&mut b, "g");
    let (_, g) = outer_endo(&mut b, "g");
    let (_, g) = outer_endo(&mut b, "g");
    let (_, g) = outer_endo(&mut b, "g");
    let (_, g) = outer_endo(&mut b, "g");
    let (_, g) = outer_endo(&mut b, "g");
    let (_, g) = outer_endo(&mut b, "g");
    let (_, h) = b.p.m.outer("h", endo);
    let (_, o) = b.p.m.outer("o", pair);
    let (_, outer) = b.p.m.outer("A", b.p.type0);
    let (_, outer) = b.p.m.outer("A", type0);
    let (_, outer_family) = b.p.m.outer("F", family);
    let (_, ty) = b.p.m.outer("K", b.p.type0);
    let (a_var, a) = b.p.m.outer("A", b.p.type0);
    let (base, ..) = b.law_2(&[(a_var, top)]);
    let (base, ..) = b.law_2(&[(g_var, constant)]);
    let (base, ..) = b.law_2(&[(g_var, id)]);
    let (base, ..) = b.law_2(&[(g_var, id)]);
    let (base, ..) = b.law_2(&[(g_var, id)]);
    let (base, ..) = b.law_2(&[(g_var, id)]);
    let (base, ..) = b.law_2(&[(g_var, id)]);
    let (base, ..) = b.law_2(&[(g_var, id)]);
    let (base, m, m_prime) = b.law_2(&[(h_var, second)]);
    let (blank, _) = b.p.m.generic("_", b.p.nat);
    let (c, c_value) = b.p.m.generic("c", b.p.nat);
    let (d, d_value) = b.p.m.generic("d", b.p.nat);
    let (e0, _) = b.p.m.generic("x", at_m0);
    let (endo, to_top) = (b.p.m.arrow(nat, nat), b.p.m.arrow(nat, top));
    let (f, _) = b.p.m.generic("f", pair);
    let (f, f_value) = b.p.m.generic("f", b.p.nat);
    let (f, f_value) = b.p.m.generic("i", fin_n0);
    let (f0, _) = b.p.m.generic("f", into);
    let (f0, f0_value) = b.p.m.generic("F", b.p.type0);
    let (f0, g0) = (
    let (ff, ff_value) = b.p.m.generic("F", to_type);
    let (field, field_value) = b.p.m.generic("b", fin_k0);
    let (fields, target) = make(b);
    let (first, last) = (probes(true), probes(false));
    let (first, second) = (b.p.m.field(b.p.pair, 0), b.p.m.field(b.p.pair, 1));
    let (first, second) = (b.p.m.field(b.p.pair, 0), b.p.m.field(b.p.pair, 1));
    let (g0, g0_value) = b.p.m.generic("g", endo);
    let (g0, g0_value) = b.p.m.generic("G", into);
    let (g_var, g) = b.p.m.outer("g", endo);
    let (g_var, g) = b.p.m.outer("g", endo);
    let (g_var, g) = outer_endo(&mut b, "g");
    let (g_var, g) = outer_endo(&mut b, "g");
    let (g_var, g) = outer_endo(&mut b, "g");
    let (g_var, g) = outer_endo(&mut b, "g");
    let (g_var, g) = outer_endo(&mut b, "g");
    let (gx, p1) = (ok(b.p.m.apply(g, x)), proj(&mut b, p, 1));
    let (h0, h0_value) = b.p.m.generic("h", endo);
    let (h_var, h) = b.p.m.outer("h", binary);
    let (hole, p0) = (b.p.m.meta(MetaId(3)), proj(&mut b, p, 0));
    let (i, _) = b.p.m.generic("i", b.p.nat);
    let (i, _) = b.p.m.generic("i", b.p.nat);
    let (i, _) = b.p.m.generic("i", b.p.nat);
    let (i, _) = b.p.m.generic("i", b.p.nat);
    let (i, _) = b.p.m.generic("i", b.p.nat);
    let (i, _) = b.p.m.generic("i", b.p.nat);
    let (i, _) = b.p.m.generic("i", b.p.nat);
    let (i, _) = b.p.m.generic("i", b.p.nat);
    let (i, _) = b.p.m.generic("i", b.p.nat);
    let (i, _) = b.p.m.generic("i", b.p.top);
    let (i, _) = b.p.m.generic("i", b.p.top);
    let (i, _) = b.p.m.generic("i", fin_n);
    let (i, _) = b.p.m.generic("i", fin_n);
    let (i, _) = b.p.m.generic("i", index);
    let (i, _) = b.p.m.generic("i", pair);
    let (i, _) = b.p.m.generic("i", pair);
    let (i, i_value) = b.p.m.generic("i", fin_k);
    let (i, j) = (b.arg("i", fin_k), b.arg("j", fin_k));
    let (i0, _) = b.p.m.generic("i", b.p.nat);
    let (id, refl) = (b.p.m.id_type(0, b.p.nat, k, k), b.p.m.refl_at(b.p.nat, k));
    let (interval, pretype) = (b.p.m.interval(), b.p.m.pretype());
    let (into_outer, with_outer) = (b.p.m.arrow(nat, outer), b.p.pair_ty(outer, outer));
    let (j, _) = b.p.m.generic("j", b.p.nat);
    let (j, _) = b.p.m.generic("j", b.p.nat);
    let (j, _) = b.p.m.generic("j", b.p.nat);
    let (j, _) = b.p.m.generic("j", b.p.nat);
    let (j, _) = b.p.m.generic("j", b.p.nat);
    let (j, _) = b.p.m.generic("j", b.p.nat);
    let (j, _) = b.p.m.generic("j", b.p.nat);
    let (j, _) = b.p.m.generic("j", b.p.nat);
    let (j, _) = b.p.m.generic("j", pair);
    let (j, _) = b.p.m.generic("j", sigma_ty);
    let (j, j_value) = b.p.m.generic("j", fin_m);
    let (k, _) = b.p.m.generic("k", b.p.nat);
    let (k, k_value) = b.p.m.generic("k", b.p.nat);
    let (k, k_value) = b.p.m.generic("k", sigma_ty);
    let (k, k_value) = b.p.m.generic("k", ty);
    let (ky, at_x) = (ok(b.p.m.apply(k, y)), ok(b.p.m.apply(hole, x)));
    let (ky, gx) = (ok(b.p.m.apply(k, y)), ok(b.p.m.apply(g, x)));
    let (l, _) = b.p.m.generic("l", ty);
    let (line, from_pre) = (b.p.m.arrow(interval, nat), b.p.m.arrow(pretype, nat));
    let (m, m_value) = b.p.m.generic("m", b.p.nat);
    let (m, m_value) = b.p.m.generic("m", b.p.nat);
    let (m, m_value) = b.p.m.generic("m", b.p.nat);
    let (m, m_value) = b.p.m.generic("m", b.p.nat);
    let (m, m_value) = b.p.m.generic("m", b.p.nat);
    let (m, m_value) = b.p.m.generic("m", b.p.nat);
    let (m, m_value) = b.p.m.generic("m", b.p.nat);
    let (m, m_value) = b.p.m.generic("m", b.p.nat);
    let (m, m_value) = b.p.m.generic("m", b.p.nat);
    let (m, m_value) = b.p.m.generic("m", f_suc_f);
    let (m, m_value) = b.p.m.generic("m", pair);
    let (m, m_value) = b.p.m.generic("m", pair);
    let (m, m_value) = b.p.m.generic("m", ty);
    let (m0, m0_value) = b.p.m.generic("m", b.p.nat);
    let (made, _) = b.case(l, 0, &[]);
    let (mixed, ones) = (b.p.pair_ty(top, nat), b.p.pair_ty(top, top));
    let (n, n_value) = b.p.m.generic("k", b.p.nat);
    let (n, n_value) = b.p.m.generic("n", b.p.nat);
    let (n, n_value) = b.p.m.generic("n", b.p.nat);
    let (n, n_value) = b.p.m.generic("n", b.p.nat);
    let (n0, _) = b.p.m.generic("n", b.p.nat);
    let (n0, n0_value) = b.p.m.generic("n", b.p.nat);
    let (n0, n0_value) = b.p.m.generic("n", b.p.nat);
    let (n0, n1) = (proj(&mut b, n, 0), proj(&mut b, n, 1));
    let (nat, top, type0) = (b.p.nat, b.p.top, b.p.type0);
    let (nat, top, type0, pair) = (b.p.nat, b.p.top, b.p.type0, nat_pair(&mut b));
    let (node, _) = b.case(b.p.vec, 1, &[a]);
    let (node, _) = b.case(e, 0, &[]);
    let (node, _) = b.case(l, 0, &[]);
    let (node, _) = b.case(l, 0, &[]);
    let (node, _) = b.case(l, 0, &[]);
    let (node, _) = b.case(l, 0, &[]);
    let (node, _) = b.case(l, 0, &[]);
    let (node, fields) = b.case(e, 0, &[]);
    let (p, r) = (b.arg("p", pair), b.arg("r", pair));
    let (p0, p1) = (ok(b.p.m.project(p, first)), ok(b.p.m.project(p, second)));
    let (p0, p1) = (proj(&mut b, p, 0), proj(&mut b, p, 1));
    let (p0, p1) = (proj(&mut b, p, 0), proj(&mut b, p, 1));
    let (p0, p1) = (proj(&mut b, p, 0), proj(&mut b, p, 1));
    let (p0, p1) = (proj(&mut b, p, 0), proj(&mut b, p, 1));
    let (r, _) = b.p.m.generic("r", ty);
    let (steps, _) = b.admitted();
    let (steps, _) = b.admitted();
    let (steps, _) = b.admitted();
    let (steps, delta) = b.admitted();
    let (steps, delta) = b.admitted();
    let (steps, delta) = b.admitted();
    let (steps, delta) = b.admitted();
    let (steps, delta) = b.admitted();
    let (steps, delta) = b.admitted();
    let (steps, delta) = b.admitted();
    let (steps, delta) = b.admitted();
    let (steps, delta) = b.admitted();
    let (steps, delta) = b.admitted();
    let (steps, delta) = b.admitted();
    let (steps, delta) = b.admitted();
    let (steps, delta) = b.admitted();
    let (steps, delta) = b.admitted();
    let (steps, delta) = b.admitted();
    let (steps, delta) = b.admitted();
    let (steps, delta) = b.admitted();
    let (steps, delta) = b.admitted();
    let (steps, delta) = b.admitted();
    let (steps, delta) = b.admitted();
    let (steps, delta) = b.admitted();
    let (steps, delta) = b.admitted();
    let (steps, delta) = b.admitted();
    let (steps, delta) = b.admitted();
    let (steps, delta) = b.admitted();
    let (steps, delta) = b.admitted();
    let (steps, delta) = b.admitted();
    let (steps, delta) = b.admitted();
    let (steps, delta) = b.admitted();
    let (steps, delta) = b.admitted();
    let (steps, delta) = b.admitted();
    let (steps, delta) = b.admitted();
    let (steps, delta) = b.admitted();
    let (steps, delta) = b.admitted();
    let (steps, delta) = b.admitted();
    let (steps, delta) = b.admitted();
    let (steps, delta) = b.admitted();
    let (steps, delta) = b.admitted();
    let (steps, end) = b.admitted();
    let (steps, end) = b.admitted();
    let (steps, end) = b.admitted();
    let (steps, end) = b.admitted();
    let (t, _) = b.p.m.generic("t", ty);
    let (t, t_value) = b.p.m.generic("t", b.p.top);
    let (t, t_value) = b.p.m.generic("t", b.p.top);
    let (t, ty) = (
    let (t, ty) = (b.p.m.tuple_value(vec![first, second]), nat_pair(b));
    let (t0, _) = b.p.m.generic("t", b.p.nat);
    let (to_top, from_top) = (b.p.m.arrow(b.p.nat, b.p.top), b.p.m.arrow(b.p.top, b.p.nat));
    let (ty, [_, nd, _]) = declare_tree(&mut b);
    let (ty, [_, nd, _]) = declare_tree(&mut b);
    let (ty, [_, nd, _]) = declare_tree(&mut b);
    let (ty, [lf, nd, tg]) = declare_tree(&mut b);
    let (ty, c2) = declare_c2(&mut b);
    let (ty, c2) = declare_c2(&mut b);
    let (v, u) = (
    let (v, v_value) = b.p.m.generic("v", pair);
    let (x, _) = b.p.m.generic("_", b.p.nat);
    let (x, _) = b.p.m.generic("x", b.p.nat);
    let (x, _) = b.p.m.generic("x", b.p.nat);
    let (x, _) = b.p.m.generic("x", b.p.nat);
    let (x, x_value) = b.p.m.generic("x", b.p.nat);
    let (x, x_value) = b.p.m.generic("x", b.p.nat);
    let (x, x_value) = b.p.m.generic("x", b.p.nat);
    let (x, y) = (b.arg("x", b.p.nat), b.arg("y", b.p.nat));
    let (x, y) = (b.arg("x", b.p.nat), b.arg("y", b.p.nat));
    let (x, y) = (b.arg("x", b.p.nat), b.arg("y", b.p.nat));
    let (y, _) = b.p.m.generic("y", b.p.nat);
    let (y, _) = b.p.m.generic("y", b.p.nat);
    let (y, _) = b.p.m.generic("y", b.p.nat);
    let (y, y_value) = b.p.m.generic("y", b.p.nat);
    let (y0, y1) = (proj(&mut b, y, 0), proj(&mut b, y, 1));
    let (y1, _) = b.p.m.generic("y", f0_value);
    let (y1, y1_value) = b.p.m.generic("y", b.p.nat);
    let (y1, y1_value) = b.p.m.generic("y", b.p.nat);
    let (y2, _) = b.p.m.generic("z", f_y);
    let (y2, _) = b.p.m.generic("z", fin_y);
    let (y2, _) = b.p.m.generic("z", ty);
    let (y3, _) = b.p.m.generic("w", f_y);
    let (y3, _) = b.p.m.generic("w", ty);
    let (zero, gp0) = (b.p.zero_value(), ok(b.p.m.apply(g, p0)));
    let (zero, gp0) = (b.p.zero_value(), ok(b.p.m.apply(g, p0)));
    let [gx, gp0, gr0, gr1] = [x, p0, r0, r1].map(|v| ok(b.p.m.apply(g, v)));
    let [n00, n01, n11] = [(n0, 0), (n0, 1), (n1, 1)].map(|(v, k)| proj(&mut b, v, k));
    let [p0, p1, r0, r1] = [(p, 0), (p, 1), (r, 0), (r, 1)].map(|(v, k)| proj(&mut b, v, k));
    let [x, y, z] = ["x", "y", "z"].map(|name| b.arg(name, b.p.nat));
    let a = b.arg("a", b.p.nat);
    let a = b.arg("a", b.p.nat);
    let a = b.arg("A", b.p.type0);
    let a_bare_field = r##"mod _ (A : Type 0) (h : Nt → A) where
    let ab1 = r##"mod _ (A B : Type 0) where
    let ab3 = r##"mod _ (A B : Type 0) where
    let against_an_outer_side = r##"mod _ (A : Type 0) (h : Nt → A) where
    let at = b.p.m.tuple_value(fields);
    let at = b.p.m.tuple_value(vec![zero, fields[0]]);
    let at_idn = r##"abbrev fi : (p : Nt × Nt) → E2 (idn (p.0) , p.1) → Nt
    let at_m0 = b.p.m.record_value(top, vec![m0_value]);
    let axiom = ok(b.p.m.eval(&Rc::new(crate::model::Term::Named("ax".into()))));
    let bb = b.arg("b", b.p.nat);
    let before = b.p.m.probes;
    let before = b.p.m.probes;
    let before = b.p.m.probes;
    let binary = b.p.m.arrow(b.p.nat, endo);
    let binary = b.p.m.arrow(b.p.top, from_nat);
    let binary = binary(&mut b);
    let binary = binary(&mut b);
    let binary = binary(&mut b);
    let binary = binary(&mut b);
    let bottom = b.p.bottom;
    let c = b.arg("c", b.p.nat);
    let c = b.entry("c", b.p.nat, Role::Copy { node });
    let c = b.entry("c", b.p.nat, Role::Copy { node });
    let c = b.entry("c", b.p.nat, Role::Copy { node });
    let c = b.entry("c", b.p.nat, Role::Copy { node });
    let c = b.entry("c", b.p.nat, Role::Copy { node });
    let c = b.entry("c", b.p.nat, Role::Copy { node: outer });
    let c1 = r##"pub data Lift : L → L → Type 0 where
    let c2 =
    let c2 = r##"pub data Lv : Type 0 where
    let c3 = r##"pub data Lv : Type 0 where
    let chosen = stuck.chosen.expect("f was chosen").var;
    let chosen = stuck.chosen.expect("p was chosen").var;
    let chosen = stuck.chosen.expect("w was chosen").var;
    let chosen = stuck.chosen.expect("w was chosen").var;
    let cod = b.p.m.arrow(fin, b.p.nat);
    let constant = b.p.m.lam_value(blank, zero);
    let constant = b.p.m.lam_value(x, b.p.nat);
    let constant = b.p.m.lam_value(x, inner);
    let d = a_block_over_the_parameter(&mut b);
    let d = b.p.m.declare_data("D", 0, vec![], vec![i, j]);
    let d = b.p.m.declare_data("D", 0, vec![k], vec![y]);
    let d = b.p.m.declare_data("D", 0, vec![n0], vec![i0]);
    let d = family(&mut b, pair, |b| {
    let d = family(&mut b, pair, |b| {
    let e = b.p.m.declare_data("E", 0, vec![], vec![i, j]);
    let e = b.p.m.declare_data("E", 0, vec![], vec![i, j]);
    let e = b.p.m.declare_data("E", 0, vec![], vec![i, j]);
    let e = b.p.m.declare_data("E", 0, vec![], vec![i, j]);
    let e = b.p.m.declare_data("E", 0, vec![], vec![i, j]);
    let e = b.p.m.declare_data("E", 0, vec![], vec![i, j]);
    let e = b.p.m.declare_data("E", 0, vec![], vec![i, j]);
    let e = b.p.m.declare_data("E", 0, vec![], vec![i]);
    let e = b.p.m.declare_data("E", 0, vec![], vec![i]);
    let e = b.p.m.declare_data("E", 0, vec![ff], vec![y1, y2, y3]);
    let e = b.p.m.declare_data("E", 0, vec![g0], vec![i]);
    let e = b.p.m.declare_data("E", 0, vec![h0], vec![i]);
    let e = b.p.m.declare_data("E", 0, vec![k], vec![j]);
    let e = b.p.m.declare_data("EP", 0, vec![], vec![i, j]);
    let e = family(&mut b, nat, |b| {
    let e = family(&mut b, nat, |b| {
    let e = family(&mut b, nat, |b| {
    let e = family(&mut b, pair, |b| {
    let e = three_fields(&mut b);
    let e = three_fields(&mut b);
    let e = three_fields(&mut b);
    let e = two_fields(&mut b);
    let e = two_fields(&mut b);
    let e = two_fields(&mut b);
    let e = two_fields(&mut b);
    let e = two_fields(&mut b);
    let e2 = family(&mut b, pair, |b| {
    let elsewhere = ok(b.p.m.instance(m, &[(h_var, constant)]));
    let endo = b.p.m.arrow(b.p.nat, b.p.nat);
    let endo = b.p.m.arrow(b.p.nat, b.p.nat);
    let endo = b.p.m.arrow(b.p.nat, b.p.nat);
    let endo = b.p.m.arrow(b.p.nat, b.p.nat);
    let endo = b.p.m.arrow(b.p.nat, b.p.nat);
    let endo = b.p.m.arrow(b.p.nat, b.p.nat);
    let endo = b.p.m.arrow(b.p.nat, b.p.nat);
    let endo = b.p.m.arrow(b.p.nat, b.p.nat);
    let endo = b.p.m.arrow(b.p.nat, b.p.nat);
    let endo = b.p.m.arrow(b.p.nat, b.p.nat);
    let endo = b.p.m.arrow(b.p.nat, b.p.nat);
    let endo = b.p.m.arrow(b.p.nat, b.p.nat);
    let endo = b.p.m.arrow(b.p.nat, b.p.nat);
    let endo = b.p.m.arrow(b.p.nat, b.p.nat);
    let endo = b.p.m.arrow(b.p.nat, b.p.nat);
    let endo = b.p.m.arrow(b.p.nat, b.p.nat);
    let endo = b.p.m.arrow(b.p.nat, b.p.nat);
    let endo = b.p.m.arrow(b.p.nat, b.p.nat);
    let endo = b.p.m.arrow(nat, nat);
    let endo = b.p.m.arrow(pair, pair);
    let endo = b.p.m.arrow(ty, ty);
    let Err(Ended::Refused(failed)) = equations(&mut b.p.m, st) else {
    let Err(Ended::Refused(failed)) = equations(&mut b.p.m, st) else {
    let Err(Ended::Refused(failed)) = equations(&mut b.p.m, st) else {
    let Err(Ended::Refused(failed)) = equations(&mut b.p.m, st) else {
    let f1 = r##"data P : Nt → Type 0 where
    let f_p0 = ok(b.p.m.apply(ff, p0));
    let f_suc_f = ok(b.p.m.apply(ff_value, suc_f));
    let f_y = ok(b.p.m.apply(ff_value, y1_value));
    let family = b.p.m.arrow(nat, type0);
    let family = b.p.m.declare_data("P", 0, vec![], vec![y1, y2]);
    let field = b.p.m.field(b.p.pair, k);
    let fields = fields.into_iter().map(|f| (f, false)).collect();
    let fields = vec![(m0, false), (e0, false), (n0, false)];
    let fields = vec![(n0, false), (f0, false), (t0, false)];
    let fin = b.p.m.data_value(b.p.fin, vec![], vec![gn]);
    let fin = b.p.m.data_value(b.p.fin, vec![], vec![gn]);
    let fin = b.p.m.data_value(b.p.fin, vec![], vec![gy]);
    let fin = b.p.m.data_value(b.p.fin, vec![], vec![n_value]);
    let fin = b.p.m.data_value(b.p.fin, vec![], vec![suc_k]);
    let fin_k = b.p.m.data_value(b.p.fin, vec![], vec![k]);
    let fin_k = b.p.m.data_value(b.p.fin, vec![], vec![k_value]);
    let fin_k0 = b.p.m.data_value(b.p.fin, vec![], vec![k0]);
    let fin_m = b.p.m.data_value(b.p.fin, vec![], vec![fields[0]]);
    let fin_m = b.p.m.data_value(b.p.fin, vec![], vec![m_value]);
    let fin_n = b.p.m.data_value(b.p.fin, vec![], vec![n]);
    let fin_n = b.p.m.data_value(b.p.fin, vec![], vec![n]);
    let fin_n = b.p.m.data_value(b.p.fin, vec![], vec![n]);
    let fin_n = b.p.m.data_value(b.p.fin, vec![], vec![n]);
    let fin_n = b.p.m.data_value(b.p.fin, vec![], vec![n]);
    let fin_n = b.p.m.data_value(b.p.fin, vec![], vec![n]);
    let fin_n = b.p.m.data_value(b.p.fin, vec![], vec![n]);
    let fin_n = b.p.m.data_value(b.p.fin, vec![], vec![n]);
    let fin_n = b.p.m.data_value(b.p.fin, vec![], vec![n_value]);
    let fin_n = b.p.m.data_value(b.p.fin, vec![], vec![n_value]);
    let fin_n0 = b.p.m.data_value(b.p.fin, vec![], vec![n0_value]);
    let fin_n0 = b.p.m.data_value(b.p.fin, vec![], vec![n0_value]);
    let fin_w = b.p.m.data_value(b.p.fin, vec![], vec![w]);
    let fin_y = b.p.m.data_value(b.p.fin, vec![], vec![y1_value]);
    let firm = |b: &mut Bench, ty: Val| ok(judge::firm(&mut b.p.m, ty)).is_some();
    let first = b.p.m.field(b.p.pair, 0);
    let first = b.p.m.field(b.p.pair, 0);
    let first = b.p.m.field(b.p.pair, 0);
    let first = b.p.m.field(sigma, 0);
    let first = b.p.m.field(sigma, 0);
    let first = b.p.m.tuple_value(vec![d_value, c_value]);
    let fn_ = ok(b.p.m.apply(f, n));
    let free = ok(b.p.m.apply(g, p0));
    let free_within = b.p.m.tuple_value(vec![free, free]);
    let from_nat = b.p.m.arrow(b.p.nat, b.p.nat);
    let g3 = b.p.m.declare_con(sort, "g3", fields, vec![]);
    let g_suc_c = ok(b.p.m.apply(g, suc_c));
    let ga = ok(b.p.m.apply(g, a));
    let ga = ok(b.p.m.apply(g, a));
    let gfn = ok(b.p.m.apply(g, fn_));
    let gi = ok(b.p.m.apply(g, f_value));
    let gi = ok(b.p.m.apply(g, i_value));
    let gm = ok(b.p.m.apply(g0_value, m_value));
    let gm = ok(b.p.m.apply(g0_value, m_value));
    let gn = ok(b.p.m.apply(g, n));
    let gn = ok(b.p.m.apply(g, n));
    let gn = ok(b.p.m.apply(g, n));
    let gn = ok(b.p.m.apply(g, n));
    let gp0 = ok(b.p.m.apply(g, p0));
    let gp0 = ok(b.p.m.apply(g, p0));
    let gp0 = ok(b.p.m.apply(g, p0));
    let gt = ok(b.p.m.apply(g, t_value));
    let gtm = ok(b.p.m.apply(gt, m_value));
    let gx = ok(b.p.m.apply(g, x));
    let gx = ok(b.p.m.apply(g, x));
    let gx = ok(b.p.m.apply(g, x));
    let gx = ok(b.p.m.apply(g, x_value));
    let gy = ok(b.p.m.apply(g, y));
    let gy = ok(b.p.m.apply(g, y));
    let gy1 = ok(b.p.m.apply(g, y1));
    let gz = ok(b.p.m.apply(g, z));
    let gz = ok(b.p.m.apply(g, z));
    let h = b.arg("h", into);
    let h = b.p.m.declare_con(sort, "h", fields, vec![]);
    let ha = ok(b.p.m.apply(h, a));
    let han = ok(b.p.m.apply(ha, n));
    let hm = ok(b.p.m.apply(h0_value, m_value));
    let hn = ok(b.p.m.apply(h, n));
    let hole = b.p.m.meta(MetaId(3));
    let i = b.arg("i", b.p.nat);
    let i = b.arg("i", fin_n);
    let id = b.p.m.lam_value(v, v_value);
    let id = b.p.m.lam_value(x, x_value);
    let id = identity(&mut b);
    let id = identity(&mut b);
    let id = identity(&mut b);
    let id = identity(&mut b);
    let id = identity(&mut b);
    let index = b.p.m.tuple_value(vec![gn, m]);
    let index = b.p.m.tuple_value(vec![gp0, hole]);
    let index = b.p.m.tuple_value(vec![gp0, p1]);
    let index = b.p.m.tuple_value(vec![gx, p1]);
    let index = b.p.m.tuple_value(vec![gx, y]);
    let index = b.p.m.tuple_value(vec![gy, gy]);
    let index = b.p.m.tuple_value(vec![n, suc_m]);
    let index = b.p.m.tuple_value(vec![zero, gp0, p1]);
    let inner = b.p.m.lam_value(y, y_value);
    let inner = b.p.m.lam_value(y, zero);
    let into = b.p.m.arrow(a, b.p.nat);
    let into = b.p.m.arrow(a, b.p.nat);
    let into = b.p.m.arrow(b.p.nat, ty);
    let into = b.p.m.arrow(b.p.nat, ty);
    let into = b.p.m.arrow(b.p.nat, ty);
    let into = b.p.m.arrow(fin, b.p.nat);
    let into = b.p.m.arrow(fin, b.p.nat);
    let into = b.p.m.arrow(fin, b.p.nat);
    let into = b.p.m.arrow(fin_n, b.p.nat);
    let into = b.p.m.arrow(fin_n0, b.p.nat);
    let into = b.p.m.arrow(pair, b.p.nat);
    let into = b.p.m.arrow(ty, f);
    let into = b.p.m.arrow(ty, f0_value);
    let j = b.arg("j", into);
    let j = b.arg("j", into);
    let j = b.arg("j", into);
    let jy = ok(b.p.m.apply(j, y));
    let k = b.arg("k", b.p.nat);
    let k = b.arg("k", b.p.nat);
    let k = b.arg("k", b.p.nat);
    let k = b.arg("k", b.p.nat);
    let k = b.arg("k", binary);
    let k = b.arg("k", binary);
    let k = b.arg("k", binary);
    let k = b.arg("k", binary);
    let k = b.arg("k", endo);
    let k = b.arg("k", endo);
    let k = b.arg("k", into);
    let k = b.arg("k", into);
    let k = b.arg("k", over_fin);
    let k = b.arg("K", wide);
    let k0 = ok(b.p.m.project(k_value, first));
    let k_p0 = ok(b.p.m.apply(k, p0));
    let kgx = ok(b.p.m.apply(k, gx));
    let kw = ok(b.p.m.apply(k, w));
    let ky = ok(b.p.m.apply(k, y));
    let l = b.arg("L", wide);
    let l = b.p.m.declare_data("L", 0, vec![], vec![i]);
    let l = declare_l(&mut b);
    let l = declare_l(&mut b);
    let l = declare_l(&mut b);
    let l = declare_l(&mut b);
    let l = declare_l(&mut b);
    let l = declare_l(&mut b);
    let l = declare_l(&mut b);
    let l = declare_l(&mut b);
    let l = family(&mut b, ty, |b| {
    let leaf = b.p.m.con_value(lf, vec![]);
    let lf = b.p.m.declare_con(sort, "lf", vec![], vec![]);
    let m = b.arg("m", fin_n);
    let m = b.arg("m", into);
    let m = b.arg("m", into);
    let m = b.entry("m", b.p.nat, Role::Copy { node });
    let m = b.entry("m", b.p.nat, Role::Copy { node });
    let m0 = ok(b.p.m.project(fields[0], first));
    let m0 = proj(&mut b, m_value, 0);
    let meta = b.p.m.meta(MetaId(3));
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut b = Bench::new();
    let mut compile = |m: &mut crate::model::Model, f: &crate::text::Function<M>| {
    let mut compile = |m: &mut crate::model::Model, f: &crate::text::Function<M>| {
    let mut layers: Vec<crate::model::RecId> = Vec::new();
    let mut p = crate::model::read::Program::new();
    let mut p = crate::model::read::Program::new();
    let mut parts = vec![gp0; 64];
    let n = b.arg("N", b.p.nat);
    let n = b.arg("n", b.p.nat);
    let n = b.arg("n", b.p.nat);
    let n = b.arg("n", b.p.nat);
    let n = b.arg("n", b.p.nat);
    let n = b.arg("n", b.p.nat);
    let n = b.arg("n", b.p.nat);
    let n = b.arg("n", b.p.nat);
    let n = b.arg("n", b.p.nat);
    let n = b.arg("n", b.p.nat);
    let n = b.arg("n", b.p.nat);
    let n = b.arg("n", b.p.nat);
    let n = b.arg("n", b.p.nat);
    let n = b.arg("n", b.p.nat);
    let n = b.arg("n", b.p.nat);
    let n = b.arg("n", b.p.nat);
    let n = b.arg("n", b.p.nat);
    let n = b.arg("n", b.p.nat);
    let n = b.arg("n", b.p.nat);
    let n = b.arg("n", b.p.nat);
    let n = b.arg("n", b.p.nat);
    let n = b.arg("n", b.p.nat);
    let n = b.arg("n", b.p.nat);
    let n = b.arg("n", nested);
    let n = b.entry("n", b.p.nat, Role::Copy { node });
    let n = b.entry("n", b.p.nat, Role::Copy { node });
    let n = b.entry("n", b.p.nat, Role::Copy { node });
    let n = b.entry("n", b.p.nat, Role::Copy { node });
    let n = b.entry("n", b.p.nat, Role::Copy { node });
    let n = b.entry("n", b.p.nat, Role::Copy { node });
    let nat = b.p.nat;
    let nat = b.p.nat;
    let nat = b.p.nat;
    let nat = b.p.nat;
    let nd =
    let nd_mk = b.p.m.con_value(nd, vec![m_value, k_value]);
    let nested = b.p.m.record_value(top, vec![gn]);
    let nested = b.p.pair_ty(pair, pair);
    let node = b.node(NodeKind::Split);
    let node = b.node(NodeKind::Split);
    let node = b.node(NodeKind::Split);
    let node = b.node(NodeKind::Split);
    let node = b.node(NodeKind::Split);
    let node = b.node(NodeKind::Split);
    let node = b.node(NodeKind::Split);
    let node = b.node(NodeKind::Split);
    let node = b.node(NodeKind::Split);
    let node = b.node(NodeKind::Split);
    let node = b.node(NodeKind::Split);
    let node = b.node(NodeKind::Split);
    let node = b.node(NodeKind::Split);
    let node = b.node(NodeKind::Split);
    let node = b.node(NodeKind::Split);
    let node = b.node(NodeKind::Split);
    let node = b.node(NodeKind::Split);
    let node = b.node(NodeKind::Split);
    let node = b.node(NodeKind::Split);
    let node = b.node(NodeKind::Split);
    let node = b.node(NodeKind::Split);
    let node = b.node(NodeKind::Split);
    let node = b.node(NodeKind::Split);
    let node = b.node(NodeKind::Split);
    let node = b.node(NodeKind::Split);
    let node = b.node(NodeKind::Split);
    let node = b.node(NodeKind::Split);
    let node = b.node(NodeKind::Split);
    let node = b.node(NodeKind::Split);
    let node = b.node(NodeKind::Split);
    let node = b.node(NodeKind::Split);
    let node = b.node(NodeKind::Split);
    let node = b.node(NodeKind::Split);
    let node = b.node(NodeKind::Split);
    let node = b.node(NodeKind::Split);
    let node = b.node(NodeKind::Split);
    let node = b.node(NodeKind::Split);
    let node = b.node(NodeKind::Split);
    let node = b.node(NodeKind::Split);
    let node = b.rec_node(b.p.vec);
    let node = b.rec_node(b.p.vec);
    let node = b.rec_node(b.p.vec);
    let node = b.rec_node(b.p.vec);
    let node = NodeId(0);
    let one = b.p.suc_value(zero);
    let our_family = b.arg("G", family);
    let ours = b.arg("B", type0);
    let outer = b.p.pair_ty(pair, b.p.nat);
    let outer = b.p.pair_ty(pair, b.p.nat);
    let outer = NodeId(9);
    let over_fin = over_fin(&mut b);
    let over_m = b.p.m.arrow(fin_m, pre);
    let over_n = b.p.m.arrow(fin_n, pre);
    let over_n = b.p.m.arrow(fin_n, pre);
    let p = b.arg("p", outer);
    let p = b.arg("p", pair);
    let p = b.arg("p", pair);
    let p = b.arg("p", pair);
    let p = b.arg("p", pair);
    let p = b.arg("p", pair);
    let p = b.arg("p", pair);
    let p = b.arg("p", pair);
    let p = b.arg("p", pair);
    let p = b.arg("p", pair);
    let p = b.arg("p", pair);
    let p = b.arg("p", pair);
    let p = b.arg("p", pair);
    let p = b.arg("p", pair);
    let p = b.arg("p", pair);
    let p = b.arg("p", pair);
    let p = b.arg("p", pair);
    let p = b.arg("p", sigma_ty);
    let p = b.arg("p", sigma_ty);
    let p = b.arg("p", ty);
    let p0 = ok(b.p.m.project(p, first));
    let p0 = ok(b.p.m.project(p, first));
    let p0 = ok(b.p.m.project(p, first));
    let p0 = ok(b.p.m.project(p, first));
    let p0 = proj(&mut b, p, 0);
    let p0 = proj(&mut b, p, 0);
    let p01 = ok(b.p.m.project(p0, second));
    let pair = b.p.pair_ty(b.p.nat, b.p.nat);
    let pair = b.p.pair_ty(b.p.nat, b.p.nat);
    let pair = b.p.pair_ty(b.p.nat, b.p.nat);
    let pair = b.p.pair_ty(b.p.nat, b.p.nat);
    let pair = b.p.pair_ty(b.p.nat, b.p.nat);
    let pair = b.p.pair_ty(b.p.nat, b.p.nat);
    let pair = b.p.pair_ty(b.p.nat, b.p.nat);
    let pair = b.p.pair_ty(b.p.nat, b.p.nat);
    let pair = b.p.pair_ty(b.p.nat, b.p.nat);
    let pair = nat_pair(&mut b);
    let pair = nat_pair(&mut b);
    let pair = nat_pair(&mut b);
    let pair = nat_pair(&mut b);
    let pair = nat_pair(&mut b);
    let pair = nat_pair(&mut b);
    let pair = nat_pair(&mut b);
    let pair = nat_pair(&mut b);
    let pair = nat_pair(&mut b);
    let pair = nat_pair(&mut b);
    let pair = nat_pair(&mut b);
    let pair = nat_pair(&mut b);
    let pair = nat_pair(&mut b);
    let pair = nat_pair(&mut b);
    let pair = nat_pair(&mut b);
    let pair = nat_pair(&mut b);
    let pair = nat_pair(&mut b);
    let pair = nat_pair(b);
    let pair = nat_pair(b);
    let partial = b.p.m.arrow(b.p.nat, pre);
    let partial = b.p.m.arrow(fin_n, pre);
    let pre = b.p.m.pretype();
    let pre = b.p.m.pretype();
    let pre = b.p.m.pretype();
    let pre = b.p.m.pretype();
    let pre = b.p.m.pretype();
    let probes = b.p.m.probes - before;
    let probes = b.p.m.probes - before;
    let probes = b.p.m.probes - before;
    let probes = |first: bool| {
    let r = b.arg("r", outer);
    let r0 = proj(&mut b, r, 0);
    let refused = Err("Stuck.ASideMayBecomeAVariable".to_owned());
    let refused = Err("Stuck.CrossesACube".to_owned());
    let remedy = r##"data S¹ : Type 0 where
    let remedy = r##"mod _ (h : Nt → Nt) where
    let rigid_within = b.p.m.tuple_value(vec![free, zero]);
    let s = b.arg("s", b.p.top);
    let s = b.arg("s", b.p.top);
    let second = b.p.m.lam_value(x, inner);
    let second = wrap(b, m_value);
    let serve: crate::model::read::Serve = std::rc::Rc::new(crate::rec::serve);
    let serve: crate::model::read::Serve = std::rc::Rc::new(crate::rec::serve);
    let side = b.p.m.con_value(c2, vec![jy, n]);
    let side = b.p.m.con_value(c2, vec![y, gx]);
    let side = b.p.m.con_value(g3, vec![gy, h, y]);
    let side = b.p.m.con_value(h, vec![gn, y, n]);
    let side = b.p.m.con_value(w, vec![tuple]);
    let side = b.p.m.lam_value(x, kgx);
    let side = b.p.m.tuple_value(vec![v, zero]);
    let side = b.p.m.tuple_value(vec![x, zero]);
    let side = b.p.m.tuple_value(vec![y0, gy1]);
    let side = b.p.m.tuple_value(vec![z, zero]);
    let side = ok(b.p.m.apply(j, m));
    let side = ok(b.p.m.apply(j, y));
    let side = ok(b.p.m.apply(k, y));
    let side = ok(b.p.m.apply(k, y));
    let side = ok(b.p.m.apply(k, y));
    let side = ok(b.p.m.apply(kw, y));
    let side = ok(b.p.m.apply(ky, at_x));
    let side = ok(b.p.m.apply(ky, gx));
    let side = ok(b.p.m.apply(ky, zero));
    let side = ok(b.p.m.apply(m, y));
    let side = ok(b.p.m.apply(m, y));
    let side = side(b, p, z);
    let side = |b: &mut Bench, ty: Val| {
    let sigma = b.p.m.declare_record("Σ", 0, vec![], vec![n, i]);
    let sigma = b.p.m.declare_record("Σ", 0, vec![], vec![n, i]);
    let sigma_ty = b.p.m.record_value(sigma, vec![]);
    let sigma_ty = b.p.m.record_value(sigma, vec![]);
    let sort = b.p.m.declare_data("C2", 0, vec![], vec![]);
    let sort = b.p.m.declare_data("G3", 0, vec![], vec![]);
    let sort = b.p.m.declare_data("H", 0, vec![], vec![]);
    let sort = b.p.m.declare_data("T", 0, vec![], vec![]);
    let sort = b.p.m.declare_data("W", 0, vec![], vec![]);
    let spelled = b.p.m.tuple_value(vec![p0, p1]);
    let st = b.st.clone();
    let st = b.st.clone();
    let st = b.st.clone();
    let st = b.st.clone();
    let stuck = b.stuck();
    let stuck = b.stuck();
    let stuck = b.stuck();
    let stuck = b.stuck();
    let stuck = b.stuck();
    let stuck = b.stuck();
    let stuck = b.stuck();
    let stuck = b.stuck();
    let stuck = b.stuck();
    let stuck = b.stuck();
    let stuck = b.stuck();
    let stuck = b.stuck();
    let stuck = b.stuck();
    let stuck = b.stuck();
    let stuck = b.stuck();
    let stuck = b.stuck();
    let stuck = b.stuck();
    let StuckAt::ASideMayBecomeAVariable {
    let StuckAt::LeftOut { entry, .. } = b.stuck().at else {
    let StuckAt::LeftOut { entry, .. } = b.stuck().at else {
    let StuckAt::LeftOut { entry, .. } = stuck.at else {
    let StuckAt::LeftOut { entry, .. } = stuck.at else {
    let StuckAt::NoStep {
    let StuckAt::Stays { entry, .. } = stuck.at else {
    let StuckAt::Stays { entry, .. } = stuck.at else {
    let StuckAt::Stays { entry, .. } = stuck.at else {
    let suc_c = b.p.suc_value(c);
    let suc_c = b.p.suc_value(c);
    let suc_f = b.p.suc_value(f_value);
    let suc_i = b.p.suc_value(i);
    let suc_k = b.p.suc_value(k);
    let suc_k = b.p.suc_value(k);
    let suc_k = b.p.suc_value(k);
    let suc_m = b.p.suc_value(m);
    let suc_m = b.p.suc_value(m_value);
    let suc_m = b.p.suc_value(m_value);
    let suc_n = b.p.suc_value(n);
    let suc_n = b.p.suc_value(n);
    let suc_n = b.p.suc_value(n);
    let suc_y = b.p.suc_value(y);
    let suc_z = b.p.suc_value(z);
    let suc_z = b.p.suc_value(z);
    let t = b.arg("t", triple);
    let t = b.p.m.con_value(nd, vec![ga, x]);
    let t = b.p.m.con_value(nd, vec![gx, x]);
    let t = b.p.m.con_value(nd, vec![tagged, x]);
    let t2 = r##"data P : Nt → Type 0 where
    let tagged = b.p.m.con_value(tg, vec![z, leaf]);
    let target = b.p.m.tuple_value(vec![k0, field_value]);
    let text = LISTS_OVER_A.to_owned()
    let text = LISTS_OVER_A.to_owned()
    let text = r##"abbrev f : (w : Nt) (v : L) (u : Nt) (q : Eq w (s u)) → Nt
    let text = r##"abbrev f : (w y : Nt) (v : L) (q : Eq w (s y)) → Nt
    let text = r##"abbrev f : (w₁ w₂ y : Nt) (q₁ : Eq w₁ (s y)) (q₂ : Eq w₂ (s (s y))) → Nt
    let text = r##"abbrev sel2 : Nt → Nt → Nt
    let text = r##"data EqR (x : Nt × Nt) : Nt × Nt → Type 0 where
    let text = r##"data P : Nt → Type 0 where
    let text = r##"data S¹ : Type 0 where
    let text = r##"data S¹ : Type 0 where
    let text = r##"pub data W (X : Type 0) : Type 0 where
    let text = r##"pub data ℕ : Type 0 where
    let text = r##"pub data ℕ : Type 0 where
    let text = r##"pub data ℕ : Type 0 where
    let tg =
    let to_nat = b.p.m.arrow(fin_k, b.p.nat);
    let to_nat = b.p.m.arrow(fin_n0, b.p.nat);
    let to_type = b.p.m.arrow(b.p.nat, b.p.type0);
    let to_type = b.p.m.arrow(b.p.nat, b.p.type0);
    let top = *layers.last().expect("ten");
    let top = b.p.top;
    let top = b.p.top;
    let tops = b.p.pair_ty(b.p.top, b.p.top);
    let triple = b.p.m.sigma_value(vec![b.p.nat, b.p.nat, b.p.nat]);
    let triple = b.p.m.sigma_value(vec![b.p.nat, b.p.nat, b.p.nat]);
    let tuple = b.p.m.tuple_value(vec![c, zero]);
    let two_variables = r##"mod _ (A : Type 0) where
    let ty = b.arg("K", b.p.type0);
    let ty = b.p.m.data_value(sort, vec![], vec![]);
    let ty = b.p.m.data_value(sort, vec![], vec![]);
    let ty = b.p.m.data_value(sort, vec![], vec![]);
    let ty = b.p.m.data_value(sort, vec![], vec![]);
    let ty = b.p.pair_ty(a, b.p.nat);
    let u = b.arg("u", top);
    let v = b.arg("v", a);
    let vec_n = b.p.vec_ty(bb, n);
    let vec_y = b.p.vec_ty(a, y);
    let w = b.arg("w", b.p.nat);
    let w = b.arg("w", b.p.nat);
    let w = b.arg("w", b.p.nat);
    let w = b.arg("w", b.p.nat);
    let w = b.arg("w", b.p.nat);
    let w = b.arg("w", b.p.nat);
    let w = b.arg("w", b.p.nat);
    let w = b.arg("w", b.p.nat);
    let w = b.arg("w", b.p.nat);
    let w = b.arg("w", b.p.nat);
    let w = b.arg("w", b.p.nat);
    let w = b.arg("w", b.p.nat);
    let w = b.arg("w", endo);
    let w = b.arg("w", endo);
    let w = b.arg("w", f);
    let w = b.arg("w", ty);
    let w = b.arg("w", ty);
    let w = b.arg("w", ty);
    let w = b.arg("w", ty);
    let w = b.arg("w", ty);
    let w = b.arg("w", ty);
    let w = b.p.m.declare_con(sort, "w", vec![(f, false)], vec![]);
    let whole: Vec<String> = (stuck.solved_whole.iter()).map(|e| b.name(e.var)).collect();
    let Why::WaitsOn { meta, asked, .. } = failed.into_parts().0 else {
    let Why::WaitsOn { meta, asked, .. } = failed.into_parts().0 else {
    let Why::WaitsOn { meta, asked, .. } = failed.into_parts().0 else {
    let wide = b.p.m.sigma_value(vec![b.p.nat; 32]);
    let with = |b: &mut Bench, part: Val, ty: Val| {
    let x = b.arg("x", b.p.nat);
    let x = b.arg("x", b.p.nat);
    let x = b.arg("x", b.p.nat);
    let x = b.arg("x", b.p.nat);
    let x = b.arg("x", b.p.nat);
    let x = b.arg("x", b.p.nat);
    let x = b.arg("x", b.p.nat);
    let x = b.arg("x", ty);
    let x = b.arg("x", ty);
    let x = b.arg("x", ty);
    let x = b.arg("x", ty);
    let x_sort = b.p.m.declare_data("X", 0, vec![f0, g0], vec![y1, y2, y3]);
    let xy = b.p.m.tuple_value(vec![x, y]);
    let xy = b.p.m.tuple_value(vec![x, y]);
    let xyz = b.p.m.tuple_value(vec![x, y, z]);
    let y = b.arg("y", a);
    let y = b.arg("y", a);
    let y = b.arg("y", b.p.nat);
    let y = b.arg("y", b.p.nat);
    let y = b.arg("y", b.p.nat);
    let y = b.arg("y", b.p.nat);
    let y = b.arg("y", b.p.nat);
    let y = b.arg("y", b.p.nat);
    let y = b.arg("y", b.p.nat);
    let y = b.arg("y", b.p.nat);
    let y = b.arg("y", b.p.nat);
    let y = b.arg("y", b.p.nat);
    let y = b.arg("y", b.p.nat);
    let y = b.arg("y", fin);
    let y = b.arg("y", fin);
    let y = b.arg("y", fin_w);
    let y = b.arg("y", nat);
    let y = b.arg("y", nested);
    let y = b.arg("y", pair);
    let y = b.entry("y", b.p.nat, Role::Index { node, position: 0 });
    let y = b.entry("y", b.p.nat, Role::Index { node, position: 0 });
    let y = b.entry("y", pair, Role::Index { node, position: 0 });
    let y = b.entry("y", pair, Role::Index { node, position: 0 });
    let z = b.arg("z", b.p.nat);
    let z = b.arg("z", b.p.nat);
    let z = b.arg("z", b.p.nat);
    let z = b.arg("z", b.p.nat);
    let z = b.arg("z", b.p.nat);
    let z = b.arg("z", b.p.nat);
    let z = b.arg("z", b.p.nat);
    let z1 = r##"mod _ (h : Nt → Nt) where
    let zero = b.p.zero_value();
    let zero = b.p.zero_value();
    let zero = b.p.zero_value();
    let zero = b.p.zero_value();
    let zero = b.p.zero_value();
    let zero = b.p.zero_value();
    let zero = b.p.zero_value();
    let zero = b.p.zero_value();
    let zero = b.p.zero_value();
    let zero = b.p.zero_value();
    let zero = b.p.zero_value();
    let zero = b.p.zero_value();
    let zero = b.p.zero_value();
    let zero = b.p.zero_value();
    let zero = b.p.zero_value();
    let zero = b.p.zero_value();
    let zero = b.p.zero_value();
    let zero = b.p.zero_value();
    let zero = b.p.zero_value();
    match ok(depend::shut(&mut b.p.m, &b.st, Typed { value: t, ty })) {
    match p.statements.iter().find(|(_, holds)| !holds) {
    ok(b.p.m.project(v, field))
    p.read(text, &serve, &mut compile)?;
    p: Prelude,
    parts[0] = zero;
    r##"pub data ℕ : Type 0 where
    refused_as_a_crossing(
    refused_as_a_crossing(
    refused_as_a_crossing(
    refused_as_a_crossing(&text);
    refused_as_a_crossing(text);
    same_twice(&mut b, |b, m| {
    shut(b, t, ty)
    st: State<M>,
    start: Vec<Entry<M>>,
    steps: Vec<Step<M>>,
    target: Vec<Typed<Val>>,
    TargetPlace, Variable,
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
    }
    }
    }
    }
    }
    }
    }
    }
    }
    } = stuck.at
    } = stuck.at
    })
    })
    });
    });
    });
    });
    });
    });
    });
    });
    });
    });
    });
    });
    });
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
  abbrev f : (a : A) (b : B) → E (a , b) → A
  abbrev f : (a b : Nt) → E2 (h a , b) → Nt
  abbrev f : (G G' : Lst A) (y : A) (x : EqA A G' (lc y G)) → Nt
  abbrev f : (G G' As : Lst A) (x : EqA A G' (apd A As G)) → Nt
  abbrev f : (n : Nt) (w : W A) (y : A) (q : EqW A w (wd (selA A n y y))) → Nt
  abbrev f : (p : A × B) (a : A) (b : B) → EqT (A × B) p (a , b) → A
  abbrev f : (p : Nt × Nt) → E2 (h (p.0) , p.1) → Nt
  abbrev f : (p p' : A) → EqT A p p' → Nt
  abbrev f : (w x1 y : Nt) (q : Eq w (g y)) (x2 : P y) (r : Eq y (h x1)) → Nt
  abbrev f : (x : S¹) (w y : Nt) (q : Eq w (k x y)) → Nt
  abbrev f : (y : Nt) (p : A) → EqT A p (h y) → Nt
  abbrev f : (y : Nt) → DT A (h y) → Nt
  abbrev fa : (w y : Nt) (q : Eq w (h y)) → R w y
  abbrev fi : (y : Nt) (p : Nt × Nt) → EqT (Nt × Nt) p (h y) → Nt
  abbrev fi : (y : Nt) → DT (Nt × Nt) (h y) → Nt
  base : S¹
  base : S¹
  base : S¹
  base : S¹
  c : (f : Nt) (e : P f) → D g p (g p f) f
  c : (n : Nt) (m : P n) → PQ n m → C
  c : S¹ → Nt → T
  c2 : (c d : Nt) → E2 (c , d)
  cons : Nt → L → L
  d0 : D zero zero zero
  d0 : D zero zero zero
  data E : A × B → Type 0 where
  dt : (m : A) → DT A m
  ec : (f : Nt) (m : P f) → E p (s f) f
  eq : {n : ℕ} → Bal n n n
  eq : {n : ℕ} → Bal n n n
  f (loop i) _ y rf = y"##,
  f _ _ rt = z
  f _ x1 _ rf x2 rf = x1"##,
  f a b (c x y) = x"##;
  f a b (c2 c d) = c
  f base _ y rf = y
  f G _ As ra = z
  f G _ y ra = z"##;
  f n _ y rw = z"##;
  f p (c2 c d) = c"##;
  f p a b rt = a"##;
  f y (dt m) = y
  f y _ rt = y
  fa _ y rf = r y"##,
  ff : Bl
  fi y (dt m) = y
  fi y _ rt = y
  fs : (n : ℕ) → Fin n → Fin (suc n)
  fz : (n : ℕ) → Fin (suc n)
  k : (a : ℕ) (b : Fin a) (d : ℕ) → D a (toℕ a b) d → D a (toℕ a b) d
  k : (a b d : ℕ) → D a (INDEX) d → D a (INDEX) d
  law : (y : Nt) (p : Nt × Nt) (x : EqT (Nt × Nt) p (h y)) → Id Nt (f (Nt × Nt) h y p x) (fi y p x)
  law : (y : Nt) (x : DT (Nt × Nt) (h y)) → Id Nt (f (Nt × Nt) h y x) (fi y x)
  law y p x = refl"##;
  law y x = refl"##;
  lc : A → Lst A → Lst A
  leaf : Avl zero
  leaf : Avl zero
  lh : {n : ℕ} → Bal (suc n) (suc n) n
  lh : {n : ℕ} → Bal (suc n) n (suc n)
  ln : Lst A
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]
  lz : (G : L) (As : L) → Lift G (app As G)
  lzero : Lv
  mem : (l : Lv) → Mem l
  nil : L
  node : {l r h : ℕ} → Bal h l r → Avl l → ℕ → Avl r → Avl (suc h)"##
  node : {l r h : ℕ} → Bal l r h → Avl l → ℕ → Avl r → Avl (suc h)"##
  p : (n : Nt) → P n
  p : (u : Nt) → P u
  param : Nt → Lv
  param : Nt → Lv
  pp : (n : Nt) → P n
  pp : (n : Nt) → P n
  pq : (u : Nt) (v : P u) → PQ u v
  ra : EqA A x x
  rc : EqC x x
  rf : Eq x x
  rh : {n : ℕ} → Bal (suc n) n (suc n)
  rh : {n : ℕ} → Bal n (suc n) (suc n)
  rl : EqL x x
  rr : EqR x x
  rt : EqT A x x
  rt : EqT x x
  rv : EqV x x
  rv : EqV x x
  rw : EqW X x x
  s : Nt → Nt
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  tt : Bl
  wd : X → W X
  wf : (i : Nt) → WF (param (s i))
  wf : (l : Lv) → WF l
  z : Nt
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
"##;
"##;
"##;
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
// ---- 11.7: a `rec` node's equations
// ---- 17.3's whole match (the witness; section 6's worked example)
// ---- 3.7: a field that One element has left unsolved is out of later blocks
// ---- 6.3's reading down, further
// ---- 6.3's third left-out: what the other side hangs on (2.3a to 2.3d; 7.5; 7.6, 4)
// ---- 6.3: Σ°
// ---- 7.1: One element
// ---- 7.2 and 8.2
// ---- 7.4's search
// ---- 7.4, the cycle
// ---- 7.8: the refusals
// ---- 8.2, further
// ---- a field on the scrutinee's side; Field passes to Binder
// ---- a position that is not plain; no merging
// ---- a whole function, through the tree (21.2.30)
// ---- an equation at a record type: whole first (7.0; 7.2a, 7.2b; 2.3e; 7.5 and 7.6 at a record type)
// ---- Law 2 (1.3, 7.11): the base and an instance take the same steps, and M' ≡ M[σ]
// ---- section 3's worked example
// ---- section 5's worked example
// ---- section 7's worked example (the inner split)
// ---- section 9's worked example
// ---- stops: no rule treats *waits* as *none* (2.11); a limit is no refusal of the text's (18.5)
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! that is left. At the end, three whole functions are compiled through the tree.
//! the stops, on the model: each as the sequence of steps, with what each binds again, and the order of Δ
//! The worked examples of sections 2, 3, 5, 6, 7, 8, 9 and 17, 11.7's equations, Law 2, 7.8's refusals and
/// (n : ℕ) → Fin n → ℕ.
/// [`shut`] of `(first , second)` at ℕ × ℕ.
/// `c : (m : ℕ) → E m (wrap m)`, at `E n n`.
/// `D (k : ℕ) : ℕ → Type 0`, `c : (i : Fin k) → D k (g i)`, g in Γ at `Fin k → ℕ`, where k is
/// `data T = lf | nd T T | tg ℕ T`.
/// `f c j (k a b d r) = suc (f c j r)` at `D (suc c) j j`, with the constructor's second index as given.
/// `L : ℕ → Type 0`, `l0 : (n : ℕ) → L n`.
/// `s … = refl`) is held by conversion at open arguments: one that does not hold is told by its name.
/// `v .k`, v at a × type.
/// A family with one index, at `index`, and one constructor `c`, whose fields and target `make` gives.
/// A function ℕ → ℕ of Γ.
/// A state in the making, as split.rs or rec.rs would hand it over.
/// An equality at any type, and a family with a bare index at any type.
/// c : (a d : ℕ) → E (a , d).
/// c : (a d e : ℕ) → E (a , d , e).
/// C2 : Type 0 ; c2 : ℕ → ℕ → C2.
/// Compiles the functions of a text, on the model; a refusal by its variant's name. A statement of the text (`s : … → Id T a b` with
/// k : ℕ → ℕ → ℕ.
/// model's reader infers no implicit argument).
/// p , z , q : Id (ℕ × ℕ) `side` p, where `side` is made from p and z.
/// the declaration's own generic k.
/// The left-hand sides of an AVL tree's right rotation. The goal and the bodies are cut down to ℕ and zero,
/// What the texts of the rule for crossings share (an equality for each type: the
/// Whether t is shut at the state as it stands (2.3e); the no by the variable that t could become.
/// which the equations do not read.
/// λ x. x at ℕ.
abbrev apd : (A : Type 0) → Lst A → Lst A → Lst A
abbrev f : (n w y : Nt) (q : Eq w (sel2 y n)) → Nt
abbrev f : (p : Nt × Nt) (x : S¹) → E2 p → Nt
abbrev f : (r : Nt × Nt) (y : Nt) (q : EqR r (s y , z)) → Nt
abbrev f : (w : C) (n : Nt) (m : P n) (r : PQ n m) (q : EqC w (c n m r)) → PQ n m
abbrev f : (w n : Nt) (d : E n w (s n)) → Nt
abbrev f : (x : S¹) (p : Nt × Nt) → E2 p → Nt
abbrev f : (x : S¹) (w : T) (y : Nt) (q : EqT w (c x y)) → Nt
abbrev fi : (a b : Nt) → E2 (idn a , b) → Nt
abbrev fi : (p p' : Nt × Nt) → EqT (Nt × Nt) p p' → Nt
abbrev g : (w₁ y w₂ u : Nt) (q₁ : Eq w₁ (s u)) (q₂ : Eq w₂ (s y)) → Nt
abbrev i : (G G' As : Lst Unit) (x : EqA Unit G' (apd Unit As G)) → Nt
abbrev idn : Nt → Nt
abbrev k : (w n : Nt) (d : D sn n w (s n)) → Nt
abbrev pub app : L → L → L
abbrev pub elem : Nt → L → Bl
abbrev pub f : (c j : ℕ) → D (suc c) j j → ℕ
abbrev pub f : (c j : ℕ) → D (suc c) j j → ℕ
abbrev pub f : (G : L) → (G' : L) → (As : L) → (x : EqL G' (app As G)) → Lift G G'
abbrev pub g : (l : Lv) → (m : Mem l) → (i : Nt) → (snd : EqV l (param (s i))) → WF l
abbrev pub h : (Z : L) → (l : Lv) → (i : Nt) → (snd : EqV l (ite (elem i Z) lzero (param i))) → WF l
abbrev pub ite : Bl → Lv → Lv → Lv
abbrev pub rotR : {n : ℕ} → Avl (suc (suc n)) → ℕ → Avl n → ℕ
abbrev pub toℕ : (n : ℕ) → Fin n → ℕ
abbrev selA : (A : Type 0) → Nt → A → A → A
abbrev sn : Nt → Nt → Nt
apd A (lc a l) m = lc a (apd A l m)
apd A ln m = m
app (cons a l) m = cons a (app l m)
app nil m = m
cl : (c d : Nt) → Id Nt (fi (c , d) (c2 c d)) c
cl : (G As : L) → Id (Lift G (app As G)) (f G (app As G) As rl) (lz G As)
cl : (i : Nt) (m : Mem (param (s i))) → Id (WF (param (s i))) (g (param (s i)) m i rv) (wf i)
cl : (n : Nt) (m : P (s n)) → Id Nt (f (s (s n)) n (ec (s n) m)) n
cl : (n : Nt) (m : P n) (r : PQ n m) → Id (PQ n m) (f (c n m r) n m r rc) r
cl : (n y : Nt) → Id Nt (f n (sel2 y n) y rf) y
cl : (u a : Nt) (l : L) → Id Nt (f (s u) (cons a l) u rf) (s (f (s u) l u rf))
cl : (y : Nt) → Id Nt (f (s y , z) y rr) y
cl : (y : Nt) → Id Nt (f (s y) (s (s y)) y rf rf) y
cl c d = refl"##;
cl G As = refl"##;
cl i m = refl"##;
cl n m = refl"##;
cl n m r = refl"##;
cl n y = refl"##;
cl u a l = refl"##;
cl y = refl
cl y = refl"##;
cl1 : (y : Nt) → Id Nt (f (s y) y nil rf) y
cl1 y = refl
cl2 : (y a : Nt) (l : L) → Id Nt (f (s y) y (cons a l) rf) (f (s (s y)) (s y) l rf)
cl2 : (y u : Nt) → Id Nt (g (s u) y (s y) u rf rf) u
cl2 y a l = refl"##;
cl2 y u = refl"##;
const AT_ANY_TYPE: &str = r##"data EqT (A : Type 0) (x : A) : A → Type 0 where
const CROSSINGS: &str = r##"pub data Nt : Type 0 where
const LISTS_OVER_A: &str = r##"data Lst (A : Type 0) : Type 0 where
const ROT_R: &str = r##"
data C : Type 0 where
data D (g : Nt → Nt → Nt) (p : Nt) : Nt → Nt → Type 0 where
data DT (A : Type 0) : A → Type 0 where
data E (p : Nt) : Nt → Nt → Type 0 where
data E2 : Nt × Nt → Type 0 where
data EqA (A : Type 0) (x : Lst A) : Lst A → Type 0 where
data EqC (x : C) : C → Type 0 where
data EqT (x : T) : T → Type 0 where
data PQ : (n : Nt) → P n → Type 0 where
data T : Type 0 where
elem i (cons a l) = elem i l
elem i nil = ff
f (loop i) _ y rt = y"##;
f (loop i) p (c2 c d) = d"##;
f _ _ y rf rf = y
f _ n (ec k m) = n
f _ n m r rc = r
f _ y rr = y
f base _ y rt = y
f base p (c2 c d) = d
f c j (k a b d r) = suc (f c j r)"##
f c j (k a b d r) = suc (f c j r)"##;
f G _ As rl = lz G As
f n _ y rf = y
f p (loop i) (c2 c d) = d"##;
f p base (c2 c d) = d
f w (cons a l) u rf = s (f w l u rf)
f w nil u rf = z
f w y (cons a l) rf = f (s (s y)) (s y) l rf
f w y nil rf = y
fi _ _ rt = z
fi a b (c2 c d) = c
fi p (c2 c d) = c
fn a_bare_field_against_a_copy_goes_to_binder_by_position() {
fn a_bare_field_against_a_later_variable_passes_to_binder() {
fn a_bare_field_against_a_repeated_index_is_solved_by_the_copy() {
fn a_bare_field_at_a_record_type_is_solved_whole() {
fn a_block_over_the_parameter(b: &mut Bench) -> SortId {
fn a_blocks_field_typed_over_w_cannot_be_left_out() {
fn a_blocks_field_typed_over_w_passes_on_too() {
fn a_component_of_a_dependent_record_is_solved_once_its_variable_is_opened() {
fn a_crossing_is_stuck() {
fn a_cycle_after_a_binder_and_a_field() {
fn a_cycle_at_a_live_variable_refutes() {
fn a_cycle_is_refuted_though_an_entry_that_stays_is_typed_over_its_variable() {
fn a_field_against_itself_is_deletion_too() {
fn a_field_at_a_record_type_is_opened_where_a_bare_place_holds_its_component() {
fn a_field_on_the_scrutinees_side_is_a_candidate() {
fn a_field_on_the_targets_side_at_a_place_that_is_not_bare_counts_as_shut() {
fn a_field_on_the_targets_side_is_no_candidate_though_the_side_becomes_it() {
fn a_field_over_a_copy_is_solved_with_the_copies_left_out() {
fn a_field_that_is_none_of_the_four_kinds_ends_the_search() {
fn a_field_that_is_searched_and_holds_nothing_is_followed_by_the_next() {
fn a_field_that_one_element_has_left_is_bound_again_by_a_later_binder() {
fn a_hypothesis_stands_in_what_is_bound_again() {
fn a_leaf_that_names_an_entry_between_a_copy_and_the_field_is_stuck_at_field() {
fn a_limit_is_told_as_a_limit() {
fn a_member_typed_over_a_later_find_through_a_head_of_gamma() {
fn a_member_whose_type_hangs_on_w_is_a_true_cycle() {
fn a_method_at_an_outer_type_is_not_read() {
fn a_neutral_on_a_variable_of_delta_is_read_head_and_spine() {
fn a_neutral_over_a_copy_and_a_field_typed_over_it_is_stuck_at_field() {
fn a_neutral_over_a_copy_is_a_no() {
fn a_numeral_costs_one_question_on_either_side_of_the_entry() {
fn a_part_at_a_type_that_is_not_firm_hangs_too() {
fn a_part_at_a_type_that_is_not_firm_is_not_read() {
fn a_part_of_a_side_that_waits_on_a_metavariable_makes_the_match_wait() {
fn a_part_that_waits_on_a_metavariable_makes_the_match_wait() {
fn a_place_that_held_a_solved_field_holds_a_solved_field() {
fn a_reachs_copy_can_be_left_alone_at_an_ordinary_step() {
fn a_rec_nodes_bare_index_solves_the_copy() {
fn a_rec_nodes_constructor_form_solves_the_index_variable_with_the_copies_left_out() {
fn a_rec_nodes_index_at_a_record_type_is_solved_whole() {
fn a_record_of_three_fields_takes_one_field_and_the_rest_twice() {
fn a_record_of_two_fields_goes_field_by_field() {
fn a_refusal_in_8_2_says_that_it_arose_at_an_opening() {
fn a_refusal_tells_what_the_earlier_equations_solved_whole() {
fn a_repeated_index_against(second_index: &str) -> String {
fn a_side_is_a_variable_up_to_eta() {
fn a_side_that_also_names_an_entry_through_a_head_of_gamma_is_stuck() {
fn a_side_that_could_be_a_variable_at_an_instance_is_stuck() {
fn a_side_that_hangs_on_the_entry_through_a_head_of_gamma_is_refused() {
fn a_side_that_hangs_on_w_itself_passes_on() {
fn a_side_that_waits_on_a_metavariable_makes_the_match_wait() {
fn a_solution_that_spells_its_variable_goes_in_as_its_witness() {
fn a_solved_fields_solution_is_not_in_the_block_and_is_left_alone_all_the_same() {
fn a_variable_against_a_tuple_of_three_fields_is_solved_whole() {
fn a_variable_at_a_nested_record_type_is_found_at_once() {
fn a_variable_that_no_part_hangs_on_is_ruled_out_wherever_it_stands() {
fn a_whole_side_that_is_a_copy_before_the_field_is_case_2() {
fn a_whole_solution_that_hangs_on_what_stands_later_passes_on_to_record() {
fn against_an_earlier_variable(b: &mut Bench, side: impl FnOnce(&mut Bench, Val, Val) -> Val) {
fn all_the_rest_is_bound_again_and_stands_last() {
fn an_entry_at_an_outer_type_is_refused_at_the_open_end() {
fn an_entry_that_stands_only_in_a_method_is_read_as_a_value() {
fn an_equation_at_a_bare_place_whose_field_is_opened_goes_by_record() {
fn an_equation_at_a_dependent_index_is_homogeneous_when_it_comes_in_hand() {
fn an_opening_goes_along_a_path_of_two_and_opens_nothing_off_it() {
fn an_opening_that_went_before_the_pass_on_stays() {
fn at_a_component_of_a_field_that_fields_other_components_are_bound_again() {
fn at_a_function_type_a_crossing_stays_refused() {
fn at_a_record_type_a_crossing_passes_on_to_record() {
fn at_an_inert_type_the_rule_fires_and_at_an_outer_type_it_does_not() {
fn beneath_a_binder_whose_type_hangs_on_what_is_copied() {
fn binary(b: &mut Bench) -> Val {
fn binders_premises_on_the_block_are_asked_of_p_before_it_is_opened() {
fn compiled(text: &str) -> Result<(), String> {
fn could_be(x: &str) -> Result<(), String> {
fn crossing(text: &str) -> Result<(), String> {
fn d_is_closed_under_what_its_members_types_hang_on() {
fn declare_c2(b: &mut Bench) -> (Val, ConId) {
fn declare_l(b: &mut Bench) -> SortId {
fn declare_tree(b: &mut Bench) -> (Val, [ConId; 3]) {
fn family(b: &mut Bench, index: Val, make: impl FnOnce(&mut Bench) -> (Vec<VarId>, Val)) -> SortId {
fn field_fires_on_its_bare_place_at_the_base_and_at_the_instance() {
fn field_leaves_d_alone_too() {
fn heads_at_an_indexed_family_go_if_the_constructor_is_invertible() {
fn how_each_part_of_a_side_reads() {
fn identity(b: &mut Bench) -> Val {
fn keep_cons_leaves_the_block_out() {
fn keep_nil_solves_the_index_and_binds_b_again() {
fn law_2_at_a_pass_on() {
fn law_2_at_a_step_that_leaves_d_alone() {
fn law_2_under_an_outer_type_at_one_element() {
fn law_2_where_a_free_part_lives_before_the_variable_that_is_named() {
fn le_trans_inner_split() {
fn nat_pair(b: &mut Bench) -> Val {
fn no_other_direction_is_tried() {
fn ok<R>(answer: Result<R, crate::stop::Stop>) -> R {
fn on_the_targets_side_it_goes_by_the_other_j() {
fn one_d_in_two_neighboring_cases_so_the_face_holds() {
fn one_element_discharges_and_solves_nothing() {
fn one_variable_on_both_sides_is_deletion_which_is_not_taken() {
fn only_a_variable_at_a_record_type_or_at_no_head_form_is_in_question() {
fn outer_endo(b: &mut Bench, name: &str) -> (VarId, Val) {
fn over_fin(b: &mut Bench) -> Val {
fn proj(b: &mut Bench, v: Val, k: usize) -> Val {
fn refused_as_a_crossing(text: &str) {
fn same_twice(b: &mut Bench, wrap: impl Fn(&mut Bench, Val) -> Val) {
fn section_8s_worked_example() {
fn shut(b: &mut Bench, t: Val, ty: Val) -> Result<(), String> {
fn shut_pair(b: &mut Bench, first: Val, second: Val) -> Result<(), String> {
fn tail_cons_goes_by_heads_and_field() {
fn tail_nil_is_refuted_by_a_conflict() {
fn the_opening_asks_what_stays_under_the_copy_of_all_that_it_binds_again() {
fn the_other_side_is_read_down_through_a_constructor_and_a_record() {
fn the_pass_on_asks_that_the_other_side_hangs_past_w() {
fn the_pass_on_asks_that_the_other_side_is_shut() {
fn the_rest_of_a_longer_record_is_asked_nothing() {
fn the_search_passes_over_what_lives_before_x() {
fn the_three_crossings_cut_down_from_the_lean_cores_text() {
fn the_walk_of_the_parts_ends_at_the_first_rigid_one() {
fn the_wall_is_stuck_at_a_record_type_too() {
fn three_fields(b: &mut Bench) -> SortId {
fn three_members_in_a_chain() {
fn two_equations_whose_ds_overlap() {
fn two_fields(b: &mut Bench) -> SortId {
fn two_variables_at_a_record_type_take_one_step_whatever_the_fields() {
fn under_an_outer_type_the_law_holds_by_refl_at_one_element() {
fn what_rules_a_variable_out() {
fn what_stays_and_does_not_depend_keeps_its_place() {
fn what_stays_over_the_solved_variable_is_stuck() {
fn what_the_other_side_hangs_on_is_left_alone() {
fn where_an_outer_type_becomes_a_record_type_the_law_holds_by_refl() {
fn where_the_copies_are_left_out_nothing_passes_on() {
fn which_types_are_firm() {
fn whole_functions_at_a_record_type() {
fn with_the_components_as_arguments_of_their_own_it_goes_apart() {
fn with_the_height_first_the_rotation_is_admitted() {
fn zip_cons_solves_the_copy_and_leaves_fields_and_hypothesis_alone() {
g _ m i rv = wf i
g _ y _ u rf rf = u
h Z _ i rv = wf (ite (elem i Z) lzero (param i))"##;
i G _ As ra = z
idn x = x
impl Bench {
ite ff a b = b
ite tt a b = a
k _ n (c _ e) = n"##;
law : (a b : Nt) (x : E2 (a , b)) → Id Nt (f idn a b x) (fi a b x)
law : (G G' As : Lst Unit) (x : EqA Unit G' (apd Unit As G)) → Id Nt (f Unit G G' As x) (i G G' As x)
law : (p p' : Nt × Nt) (x : EqT (Nt × Nt) p p') → Id Nt (f (Nt × Nt) p p' x) (fi p p' x)
law a b x = refl"##;
law G G' As x = refl"##;
law p p' x = refl"##;
mod _ (A : Type 0) where
mod _ (g h : Nt → Nt) where
mod _ (h : Nt → Nt × Nt) where
mod _ (h : Nt → Nt × Nt) where
mod _ (k : S¹ → Nt → Nt) where
pub data Avl : ℕ → Type 0 where
pub data Avl : ℕ → Type 0 where
pub data Bal : ℕ → ℕ → ℕ → Type 0 where
pub data Bal : ℕ → ℕ → ℕ → Type 0 where
pub data Bl : Type 0 where
pub data D : ℕ → ℕ → ℕ → Type 0 where
pub data D : ℕ → ℕ → ℕ → Type 0 where
pub data Eq (x : Nt) : Nt → Type 0 where
pub data EqL (x : L) : L → Type 0 where
pub data EqV (x : Lv) : Lv → Type 0 where
pub data EqV (x : Lv) : Lv → Type 0 where
pub data EqW (X : Type 0) (x : W X) : W X → Type 0 where
pub data Fin : ℕ → Type 0 where
pub data L : Type 0 where
pub data Mem : Lv → Type 0 where
pub data WF : Lv → Type 0 where
pub data WF : Lv → Type 0 where
rotR (node eq a x b) y c = zero
rotR (node lh a x b) y c = zero
rotR (node rh a x (node eq b z d)) y c = zero
rotR (node rh a x (node lh b z d)) y c = zero
rotR (node rh a x (node rh b z d)) y c = zero"##;
sel2 y (s _) = z
sel2 y z = y
selA A (s _) x y = y
selA A z x y = x
sn a f = f
struct Bench {
toℕ n (fs m i) = suc (toℕ m i)
toℕ n (fz m) = zero
use crate::depend;
use crate::deriv::{Outcome, SolvedBy, Step};
use crate::faces;
use crate::judge;
use crate::lower::{self, carry, carry::Family};
use crate::model::prelude::Prelude;
use crate::model::{ConId, M, MetaId, SortId, Span, Val, VarId};
use crate::sem::{Asked, Bound, Hint, Premise, Rule, Sem, Side, Typed};
use crate::state::{
use crate::text::{Form, PatPlace};
use crate::why::{Arose, Ended, Near, Stuck, StuckAt, ValueKind, Why};
use std::rc::Rc;
use super::equations;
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
};
