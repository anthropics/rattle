



















































































                            ..antt_terms::syntax::ArenaCapacity::with_nodes(1 << 16)
                            runs: 1 << 13,
                        .with_max_steps(max_steps),
                        antt_terms::syntax::ArenaCapacity {
                        },
                    "{said}"
                    (d.name.clone(), d.status, said.unwrap_or_default())
                    ),
                    .contains("generated from this declaration was refused")
                    .finding()
                    .first()
                    .map(|e| e.message.finding())
                    .unwrap_or_default(),
                    .with_arena(antt_terms::syntax::ArenaCapacity::with_nodes(1 << 16)),
                    // 65,536 nodes, and 8,192 entries in each table of runs (`with_nodes` alone would give 65,536, and a tree cannot fill those before the nodes)
                    antt_terms::store::Limits::on(antt_terms::StackBudget::UNLIMITED)
                    antt_terms::store::Limits::on(antt_terms::StackBudget::UNLIMITED).with_arena(
                    k.con(suc, &[k.v(3, 0)]),
                    k.con(suc, &[k.v(3, 0)]),
                    k.con(suc, &[k.v(3, 1)]),
                    k.con(zero, &[]),
                    k.v(3, 1),
                    k.v(3, 2),
                    k.v(3, 2),
                    kk,
                    let said = d.errors.first().map(|e| e.message.finding());
                    r,
                    said.contains("term arena is full") && said.contains(table),
                "((p : Id A a b) (q : Id (D A) x y) → Id (Id (D A) (c{j} a x) (c{j} b y)) e (D.ap_c{j} A a x b y p q) → R) → R"
                "(A : Type 0) → (B : A → Type 0) → (C : (a : A) → B a → Type 0) → (a : A) → (a' : A) → (b : B a') → C a' b → Id A a a' → (x : B a) × C a x"
                "{NAT}abbrev y : ℕ
                "{NAT}data Sg (A : Type 0) (B : A → Type 0) : Type 0 where
                "{} nodes are left in the arena (the refused congruence's term alone is ≈50,000)",
                "{}",
                && z.errors[0].message.finding().contains("tail_c_d"),
                &[
                &[
                &src,
                &src,
                ),
                ),
                );
                ..CheckOptions::on(stack)
                .collect();
                .derived
                .expect("D")
                .expect(n)
                .find(|d| d.name == "D")
                .find(|g| g.name == n)
                .find(|g| g.name == ty)
                .generated
                .get(&(s.data.0, s.sort))
                .iter()
                .kernel
                .map(|(_, g)| g)
                .map(|(_, g)| g)
                .map(|d| {
                .rows()
                .rows()
                .starts_with("(A : Type ℓ₁) → (B : Type ℓ₂) → Type (ℓ₁ ⊔ ℓ₂ ⊔ κ) → "),
                .steps
                .table
                .table
                .unwrap_or_else(|| panic!("{ty} derived"));
                .unwrap_or_else(|| panic!("{ty}"));
                ],
                ],
                allow_holes: true,
                antt_terms::store::Limits::on(antt_terms::StackBudget::UNLIMITED)
                assert!(
                assert!(id.is_some(), "{ty}");
                assert_eq!(*status, crate::session::Status::Admitted, "{name}: {said}");
                assert_eq!(*status, crate::session::Status::Rejected, "{said}");
                c.globals.terms().len()
                c.globals.terms().len() < at_most,
                crate::session::CheckOptions::under(
                crate::session::CheckOptions::under(
                d.errors
                d.errors[0].message.finding()
                d.errors[0].message.finding().contains("`D.ap_c`"),
                d.status,
                e.message
                k.def(noconf, true),
                k.def(noconf, true),
                k.lam("m", k.refl()),
                k.pi("m", k.nat(), k.id(inner, lhs, k.refl())),
                nat,
                nat,
                nat,
                panic!("{ty}")
                prim,
                prim,
                prim,
                ts: c.globals.terms(),
                ts: c.globals.terms(),
                ts: c.globals.terms(),
                })
             abbrev add : ℕ → ℕ → ℕ\nadd zero n = n\nadd (suc m) n = suc (add m n)\n\
             abbrev big : ℕ\nbig = dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (suc zero)))))))))))\n\
             abbrev dbl : ℕ → ℕ\ndbl zero = zero\ndbl (suc n) = suc (suc (dbl n))\n\
             abbrev g : ℕ → ℕ → ℕ\ng a b = a\n\n{big}abbrev s : ℕ\ns = g (suc zero) zero\n\nabbrev t : T\nt = node leaf leaf\n"
             data D : Type 0 where\n  c : (n : ℕ) → Q n → D\n"
             data D : Type 0 where\n  c : (x0 : ℕ) → (x1 : El x0) →"
             {mark}Q : ℕ → Type 0\nQ n = P (add big n)\n\
            "(A : Type 0) → (B : A → Type 0) → (a : A) → (a' : A) → ℕ → (A → B a') → ℕ → Id A a a' → ℕ × (A → B a) × ℕ"
            "(A : Type 0) → (B : A → Type 0) → (a : A) → (x : B a → W A B) → (a' : A) → (x' : B a' → W A B) → (e : Id A a a') → Id (B a → W A B) x (tr A a (λ y. B y → W A B) a' e x') → Id (W A B) (sup a x) (sup a' x')"
            "(A : Type 0) → (B : A → Type 0) → (a : A) → (x : B a) → (a' : A) → (x' : B a') → (e : Id A a a') → Id (B a) x (tr A a (λ y. B y) a' e x') → Id (Sg A B) (pair a x) (pair a' x')"
            "(A : Type 0) → (B : A → Type 0) → (a : A) → (x : ℕ) → (x' : A → B a) → (x'' : ℕ) → (a' : A) → (x3 : ℕ) → (x4 : A → B a') → (x5 : ℕ) → (e : Id A a a') → Id ℕ x (Un.tail_un_0 A B a a' x3 x4 x5 e).0 → Id (A → B a) x' (Un.tail_un_0 A B a a' x3 x4 x5 e).1 → Id ℕ x'' (Un.tail_un_0 A B a a' x3 x4 x5 e).2 → Id (Un A B) (un a x x' x'') (un a' x3 x4 x5)"
            "(A : Type 0) → (B : A → Type 0) → (C : (a : A) → B a → Type 0) → (a : A) → (a' : A) → (b : B a') → C a' b → Id A a a' → (x : B a) × C a x"
            "(A : Type 0) → (B : A → Type 0) → (C : (a : A) → B a → Type 0) → (a : A) → (b : B a) → (x : C a b) → (a' : A) → (b' : B a') → (x' : C a' b') → (e : Id A a a') → (e' : Id (B a) b (T3.tail_mk_0 A B C a a' b' x' e).0) → Id (C a b) x (tr (B a) b (λ y. C a y) (T3.tail_mk_0 A B C a a' b' x' e).0 e' (T3.tail_mk_0 A B C a a' b' x' e).1) → Id (T3 A B C) (mk a b x) (mk a' b' x')"
            "(A : Type 0) → (B : A → Type 0) → (x : Tr A B) → (a : A) → (x' : B a) → (x'' : Tr A B) → (a' : A) → (x3 : B a') → Id (Tr A B) x x'' → (e : Id A a a') → Id (B a) x' (tr A a (λ y. B y) a' e x3) → Id (Tr A B) (node x a x') (node x'' a' x3)"
            "(A : Type 0) → (x : A) → (x' : List A) → (x'' : A) → (x3 : List A) → Id A x x'' → Id (List A) x' x3 → Id (List A) (cons x x') (cons x'' x3)"
            "(A : Type ℓ) → (R : Type (ℓ ⊔ κ)) → (s : Dec A) → (t : Dec A) → (e : Id (Dec A) s t) → Prim.Dec.NoConfusion {ℓ, κ} A R s t e"
            "(A : Type ℓ) → Type (ℓ ⊔ κ) → (s : Maybe A) → (t : Maybe A) → Id (Maybe A) s t → Type (ℓ ⊔ κ)"
            "(A : Type ℓ₁) → (B : Type ℓ₂) → (x : A) → (x' : A) → Id A x x' → Id (Sum A B) (inl x) (inl x')"
            "(R : Type κ) → (s : ℕ) → (t : ℕ) → (e : Id ℕ s t) → ℕ.NoConfusion R s t e"
            "(R : Type κ) → (s : ℕ) → ℕ.NoConfusion R s s refl"
            "(X : Type ℓ) → (x : X) → (X' : Type ℓ) → (x' : X') → (e : Id (Type ℓ) X X') → Id X x (tr (Type ℓ) X (λ y. y) X' e x') → Id (Dyn {ℓ}) (dyn X x) (dyn X' x')"
            "(x : ℕ) → (x' : L) → (x'' : ℕ) → (x3 : L) → Id ℕ x x'' → Id L x' x3 → Id L (x ∷ x') (x'' ∷ x3)"
            "(x : ℕ) → (x' : ℕ) → Id ℕ x x' → Id ℕ (suc x) (suc x')"
            "data D (A : Type 0) : Type 0 where
            "Even.ap_esuc",
            "Even.ap_ezero",
            "Even.Below",
            "Even.diag",
            "Even.no_confusion",
            "Even.NoConfusion",
            "Odd.ap_osuc",
            "Odd.diag",
            "Odd.no_confusion",
            "Odd.NoConfusion",
            "Odd.rec_below",
            "suc (suc (suc (suc zero)))"
            "suc (suc zero)"
            "S¹.Below",
            "S¹.NoConfusion",
            "table of arguments",
            "table of term nodes",
            "the refused declaration left something in the final tables ({table})"
            "Type κ → (s : ℕ) → (t : ℕ) → Id ℕ s t → Type κ"
            "Vec.ap_nil",
            "Vec.NoConfusion",
            "{:?}",
            "{:?}",
            "{:?}",
            "{ap}"
            "{max_steps}: {said}"
            "{NAT}abbrev F : ℕ → Type 0\nF n = ℕ\ndata T : Type 0 where\n  mk : (n : ℕ) → {ty} → ℕ → T\n"
            "{NAT}data D : Type 0 where
            "{NAT}data D : Type 0 where\n  nil : D\n{cons}\nf : D → ℕ\nf nil = zero\n{clauses}"
            "{NAT}data El (a : ℕ) : Type 0 where\n  el : El a\n\nabbrev out : {{a : ℕ}} → El a → ℕ\nout el = zero\n\n\
            "{NAT}data P : ℕ → Type 0 where\n  p : (n : ℕ) → P n\n\
            "{NAT}data T : Type 0 where\n  leaf : T\n  node : T → T → T\n\n\
            "{nf}"
            "{nf}"
            "{said}"
            "{} nodes are left in the arena",
            "{}",
            "{}",
            "{}{leaf}{}",
            &format!(
            &format!(
            &src,
            (
            (
            (decls, c.globals.terms().final_lengths())
            (ty, k.lam("m", k.lam("n", k.lam("e", b))))
            (ty, k.lam("n", k.lam("e", k.lam("R", b))))
            )
            )
            )
            ),
            ),
            ),
            ),
            );
            );
            );
            );
            );
            );
            .add_definition("sucInj", &[], ty, body)
            .add_definition("sucInjComputes", &[], ty, body)
            .add_definition("zeroNotSuc", &[], ty, body)
            .collect();
            .collect::<Vec<_>>()
            .derived
            .expect("derived for ℕ")
            .expect("sucInj m m refl ≡ refl by computation");
            .expect("sucInj: NoConfusion computes on suc/suc");
            .expect("zeroNotSuc: NoConfusion is R off the diagonal");
            .expect("ℕ is unindexed");
            .get(&(nat.data.0, 0))
            .globals
            .iter()
            .map(|d| (&d.name, &d.errors))
            .map(|k| format!("  c{k} : {}D A\n", if k == 0 { "" } else { "A → D A → " }))
            .no_confusion_fn
            .table
            // and `x`; and, where the KERNEL refused the congruence, the one copy of its fifty
            // and what the arena holds afterward: the prelude, the declaration, its constructors
            // the generator built and did not submit went with the arena's scratch region.
            // thousand nodes that was submitted, which stays as any refused candidate's does. What
            ["T.ap_mk", "T.NoConfusion"].map(|name| c.normal_form(name).expect(name))
            antt_terms::StackBudget::UNLIMITED,
            antt_terms::StackBudget::UNLIMITED,
            ap.contains("Ev.tail_emk_0") && ap.contains("Ev.tail_emk_1"),
            assert!(
            assert!(
            assert!(c.accepted(), "{:?}", c.decls);
            assert!(c.accepted(), "{n} chained fields: {:?}", c.decls);
            assert!(c.accepted(), "{n} constructors: {:?}", c.decls);
            assert!(c.accepted(), "{n} constructors: {:?}", c.decls);
            assert!(c.accepted(), "{n} fields: {:?}", c.decls);
            assert!(c.ty(n).is_none(), "{n} was derived");
            assert!(c.ty(n).is_none(), "{n} was derived");
            assert!(c.ty(n).is_none(), "{n} was derived");
            assert!(c.ty(n).is_some(), "{n} not derived");
            assert_eq!(d.errors.len(), 1, "{:?}", d.errors);
            assert_eq!(d.errors[0].kind.name(), "ResourceLimit");
            assert_eq!(d.errors[0].limit, Some(crate::elab::error::Limit::Steps));
            assert_eq!(d.status, crate::session::Status::Rejected, "{d:?}");
            assert_eq!(x.status, crate::session::Status::Admitted, "{x:?}");
            binders += u32::from(matches!(node, Tm::Pi(..)))
            c.decls
            c.globals.terms().len()
            c.globals.terms().len() < 40_000,
            c.normal_form("four").expect("four"),
            c.normal_form("t2").expect("t2 normalizes"),
            c.table
            c.ty("Od.tail_omk_1").as_deref(),
            c.ty("Odd.NoConfusion").as_deref(),
            c.ty("Vec.Below").as_deref(),
            crate::session::CheckOptions::under(
            d.errors[0].message.finding()
            d.errors[0].message.finding()
            d.errors[0].message.finding().contains("steps"),
            each_item_has_its_own_nodes(&checked.globals)
            f.steps.kernel
            false => "R".to_string(),
            first.is_some_and(|e| {
            for id in [dv.below_ty, dv.below, dv.rec] {
            format!(" {leaf})").repeat(depth)
            format!("({head} ").repeat(depth),
            format!("abbrev big : T\nbig = {}\n\n", nest("node", "leaf", 4_100)),
            format!("abbrev big : ℕ\nbig = {}\n\n", nest("g", "zero", 33_000)),
            format!("{s} ↦ λ t. elim t as (λ t'. Id (D A) ({s}) t' → Type 0) [ {inner} ]")
            held.entry(t).or_insert(Vec::new()).push(name.clone());
            held[&node]
            held[&node].iter().all(|it| *it == name),
            if name == "big" {
            inj.steps.kernel
            left_with, left_without,
            let b = k.app(
            let b = k.app(
            let c = check_file(&decl(n), antt_terms::StackBudget::UNLIMITED);
            let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
            let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
            let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
            let c = check_within(&decl(n), None);
            let c = check_within(&src, Some(max_steps));
            let c = crate::session::check_file_with(
            let c = crate::session::check_file_with(
            let checked = check_modules(&roots, &mut modules, opts).expect("it opens");
            let cod = k.id(k.nat(), k.v(3, 0), k.v(3, 1));
            let d = c.decls.iter().find(|d| d.name == "D").expect("D");
            let d = c.decls.iter().find(|d| d.name == "D").expect("D");
            let decls = (c.decls.iter())
            let dv = c
            let e_ty = k.id(k.nat(), k.con(suc, &[k.v(2, 0)]), k.con(suc, &[k.v(2, 1)]));
            let e_ty = k.id(k.nat(), k.con(zero, &[]), k.con(suc, &[k.v(1, 0)]));
            let f = c.decls.iter().find(|d| d.name == "f").expect("f");
            let first = c.decls.last().and_then(|d| d.errors.first());
            let g = c
            let inj = c.decls.iter().find(|d| d.name == "inj").expect("inj");
            let inner = cases(&|k| format!("{} ↦ λ e. {}", con(k, " b y"), case(j, k)));
            let inner = k.id(k.nat(), k.v(1, 0), k.v(1, 0));
            let is_own = |it: &(TmId, u32)| it.1 > 0 || declared || matches!(node, Tm::RecTy(_));
            let k = K {
            let k = K {
            let k = K {
            let KernelRef::Sort(s) = g.kernel else {
            let kk = k.lam("e₁", k.lam("α", k.v(5, 3)));
            let lhs = k.app(k.def(suc_inj, false), &[k.v(1, 0), k.v(1, 0), k.refl()]);
            let mut modules = MemoryModules(texts.into_iter().collect());
            let opts = CheckOptions {
            let r = k.id(k.nat(), k.v(3, 0), k.v(3, 1));
            let roots: Vec<String> = texts.iter().map(|it| it.0.clone()).collect();
            let s = con(j, " a x");
            let src = format!("{}abbrev x : D → D\nx y = y\n", decl(n));
            let started = super::OnCpu::start();
            let took = started.elapsed();
            let ty = k.pi("m", k.nat(), k.pi("n", k.nat(), k.pi("e", e_ty, cod)));
            let ty = k.pi("n", k.nat(), k.pi("e", e_ty, k.pi("R", k.ty0(), k.v(3, 2))));
            let under = ts.children_under(t).into_iter().filter(is_own);
            let x = c.decls.iter().find(|d| d.name == "x").expect("x");
            nf.contains("((e3 : Id ℕ x x'') → Id {0} (Id ℕ (suc x) (suc x'')) e''"),
            nf.contains("zero ↦ λ e''. (Id (Id ℕ zero zero) e'' refl → R) → R"),
            own.extend(under.map(|it| (it.0, name.clone())));
            panic!()
            panic!()
            panic!()
            s.push_str(&format!(" (x{k} : El (out x{})) →", k - 1));
            s.spawn(|| check(folder));
            said.contains("`D.ap_c`") && said.contains("term arena is full"),
            said.contains("the comparison under way asked"),
            self.l0()
            self.ts.level_args(&[])
            Some(
            Some("(A : Type 0) → ((x : ℕ) → Vec A x → Type κ) → (x : ℕ) → Vec A x → Type κ")
            Some("Type κ → (s : Odd) → (t : Odd) → Id Odd s t → Type κ")
            took
            true => format!(
            true if j == 0 => "(Id (Id (D A) c0 c0) e refl → R) → R".to_string(),
            ty("Dyn.ap_dyn"),
            ty("L.ap_◌∷◌"),
            ty("List.ap_cons"),
            ty("Maybe.NoConfusion"),
            ty("Prim.Dec.no_confusion"),
            ty("Sg.ap_pair"),
            ty("Sum.ap_inl"),
            ty("Sum.NoConfusion")
            ty("Sum.NoConfusion")
            ty("T3.ap_mk"),
            ty("T3.tail_mk_0"),
            ty("Tr.ap_node"),
            ty("Un.ap_un"),
            ty("Un.tail_un_0"),
            ty("W.ap_sup"),
            ty("ℕ.ap_suc"),
            ty("ℕ.diag"),
            ty("ℕ.no_confusion"),
            ty("ℕ.NoConfusion"),
            z.errors
            z.errors
            z.errors[0].message.finding().contains("indexed family")
            z.errors[0].message.finding().contains("tail helper"),
            }
            }
            } else {
            })
            };
            };
            };
            };
            };
        "  c : (n : ℕ) → Q n → D\n  c2 : (a b e : ℕ) → P a → P b → P e → P (add a (add b e)) → D\n",
        "  c : (n : ℕ) → Q n → D\n",
        "8 chained fields generated {eight} steps but 16 generated {sixteen} — more than 24×"
        "[needs a calm machine] {n} fields took {small_t:?} but {large_n} took {large_t:?} — more than 40×"
        "{:?}",
        "{narrow} kernel steps at 2 constructors, {wide} at 256"
        "{NAT}
        "{NAT}
        "{NAT}
        "{NAT}
        "{NAT}
        "{NAT}
        "{NAT}
        "{NAT}
        "{NAT}
        "{NAT}
        "{NAT}
        "{NAT}
        "{NAT}data D : Type 0 where\n  c : {}D\n\nabbrev x : D → D\nx y = y\n",
        "{said}"
        "{without:?}"
        "ℕ → ".repeat(300)
        (
        (
        (without.iter()).all(|d| d.1 == crate::session::Status::Admitted),
        )
        )
        )
        ),
        ),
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
        );
        );
        );
        );
        );
        .collect();
        .collect();
        .decls
        .expect("D")
        .filter(|(_, said)| said.contains("were refused before any was built"))
        .last()
        .map(|k| format!("  c{k} : ℕ → D → D\n"))
        .map(|max_steps| (max_steps, d_under(two.clone(), max_steps).1))
        .step_by(47)
        .steps;
        //            = λ n e R. ℕ.no_confusion {0} R zero (suc n) e
        //        = λ m n e. ℕ.no_confusion {0} (Id ℕ m n) (suc m) (suc n) e (λ e₁ α. e₁)
        // (an indexed family gets the course-of-values equipment, its motive over the indices)
        // (its binders: the scrutinee side at the dependent position, the constructor side from
        // (nor tail helpers: `cons`'s `n` is a dependent position with two fields after it)
        // (within an item two equal terms are one node)
        // 4,100 nodes and 8,200 arguments
        // 66,000 nodes and no entry of a run
        // `(x{k} : F x{k-1})` with `abbrev F x = ℕ` only mentions it: such fields are independent.)
        // `out x` is stuck on the variable `x`, so every field's type depends on the field before it. (A chain
        // a congruence belongs to its constructor's own sort
        // a field mentioned only under a binder of a later field's type still counts as mentioned:
        // admission, its diag, is what checks all of it computes
        // an infinitary recursive field transported; a field strictly below the type's universe
        // an operator constructor's congruence is `L.ap_◌∷◌`
        // between them rides in the helper's record) and every later component is a projection
        // computation: sucInj m m refl ≡ refl, so  refl : Id (Id ℕ m m) (sucInj m m refl) refl
        // congruences: Eqs is plain Ids over a non-dependent telescope …
        // hypothesis binder (after the recursive field) before a dependent external pair
        // it on, the equation; its value the Σ of the later fields moved into `B a`, `C a _`),
        // NoConfusion / diag / no_confusion, with the universe padding κ ⊔ ℓ_Y (= κ at ℓ_Y = 0)
        // sucInj : (m n : ℕ) → Id ℕ (suc m) (suc n) → Id ℕ m n
        // the diagonal case hands back the field equations and the coherence with ap_c; the rest R
        // the prelude's own data types have them too (`Dec`; `Unit` is a record, not data)
        // the three definitions exist for every qualifying type here, in the table by id
        // then its last component along e₂ by a bare `Prim.tr` (one field remains) — T3's
        // three fields follow it, so its tail moves through the helper `Un.tail_un_0` (the ℕ
        // two later dependent fields: the tail moves along e₁ through the helper `T3.tail_mk_0`
        // two level parameters (Id at the field's own universe, padding at the type's); a
        // zeroNotSuc : (n : ℕ) → Id ℕ zero (suc n) → (R : Type 0) → R
        // … and transports the constructor side along the earlier equation over a dependent one
        ] {
        ] {
        antt_terms::with_large_stack(move |_| {
        antt_terms::with_large_stack(move |_| {
        antt_terms::with_large_stack(move |_| {
        antt_terms::with_large_stack(move |_| {
        antt_terms::with_large_stack(move |_| {
        antt_terms::with_large_stack(move |_| {
        antt_terms::with_large_stack(move |_| {
        antt_terms::with_large_stack(move |_| {
        antt_terms::with_large_stack(move |stack| {
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(c.accepted(), "{:?}", c.decls);
        assert!(c.ty("Vec.below").is_some() && c.ty("Vec.rec_below").is_some());
        assert!(c.ty("Vec.tail_cons_0").is_none());
        assert!(c.ty("ℕ.no_confusion").is_some());
        assert!(nf.contains("suc x ↦ λ e''. R"), "{nf}");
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
        assert_eq!(binders, 4);
        assert_eq!(c.normal_form("t").expect("t normalizes"), "suc zero");
        assert_eq!(c.normal_form("t").expect("t normalizes"), "suc zero");
        assert_eq!(c.verdict(), crate::session::Verdict::OutOfMemory);
        assert_eq!(d.errors.len(), 1, "{:?}", d.errors);
        assert_eq!(d.errors[0].kind.name(), "ResourceLimit");
        assert_eq!(d.errors[0].kind.name(), "ResourceLimit", "{:?}", d.errors);
        assert_eq!(d.errors[0].limit, Some(crate::elab::error::Limit::Arena));
        assert_eq!(d.status, crate::session::Status::Rejected, "{d:?}");
        assert_eq!(ty("ℕ.ap_zero"), "Id ℕ zero zero");
        assert_eq!(with.len(), without.len() + 1);
        assert_eq!(x.errors[0].kind.name(), "NotYetSupported", "{:?}", x.errors);
        assert_eq!(x.status, crate::session::Status::Admitted, "{x:?}");
        assert_eq!(y.errors[0].kind.name(), "Scope", "{:?}", y.errors);
        assert_eq!(z.errors[0].kind.name(), "NotYetSupported", "{:?}", z.errors);
        assert_eq!(z.errors[0].kind.name(), "Scope", "{:?}", z.errors);
        c.accepted(),
        c.decls
        c.globals
        c.globals
        crate::session::CheckOptions::under(steps.map_or(limits, |it| limits.with_max_steps(it)));
        crate::session::Status::Admitted
        d_under(src("abbrev "), 10_000_000).0,
        each_item_has_its_own_nodes(&c.globals);
        f(c)
        for (name, status, said) in &with {
        for folder in folders.flatten() {
        for k in 2..n {
        for n in [
        for n in [
        for n in ["Ev.tail_omk_1", "Od.tail_emk_0", "Od.tail_omk_0"] {
        for n in ["Even.ap_osuc", "Odd.ap_esuc"] {
        for ty in ["ℕ", "List", "W", "Tree"] {
        format!(
        format!(
        format!(
        format!("{NAT}data D : Type 0 where\n  c : {}D\n", "ℕ → ".repeat(n))
        item(&d.sorts[0].name, types.collect(), true);
        item(&one.name, terms.collect(), false);
        item(&r.name, fields.chain([r.formation_ty]).collect(), true);
        large_t < small_t * 40,
        let (ty, body) = {
        let (ty, body) = {
        let (ty, body) = {
        let (with, left_with) = check(&big);
        let (z, mut binders) = (c.globals.def(z).expect("admitted").ty, 0);
        let a = self.ts.args(xs);
        let ap = c.ty("Ev.ap_emk").expect("Ev.ap_emk");
        let c = (limits.map(|it| check_within(&decl(16), Some(it)))).find(names_one);
        let c = c.expect("at some limit one is refused");
        let c = check_file(
        let c = check_file(
        let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
        let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
        let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
        let c = crate::session::check_file_with(
        let case = |j, k| match j == k {
        let cases = |of: &dyn Fn(usize) -> String| (0..n).map(of).collect::<Vec<_>>().join(" | ");
        let clauses: String = (0..n).map(|k| format!("f (c{k} x) = f x\n")).collect();
        let con = |k, fields| format!("c{k}{}", if k == 0 { "" } else { fields });
        let cons: String = (0..n)
        let cons: String = (0..n).map(|k| format!("  c{k} : D → D\n")).collect();
        let cons: String = (0..n).map(|k| format!("  c{k} : ℕ → D\n")).collect();
        let d = c.decls.iter().find(|d| d.name == "D").expect("D");
        let d = c.decls.iter().find(|d| d.name == "D").expect("D");
        let fields = (0..r.fields.len()).map(|k| ts.field(r.fields, k).1);
        let files = std::fs::read_dir(folder.path()).into_iter().flatten();
        let h = self.ts.add(Tm::DataTy(self.prim.id, self.l0()));
        let holder = globals.lookup(&Made::Unfolding.below(&d.name));
        let KernelRef::Con(suc) = kref("suc") else {
        let KernelRef::Con(zero) = kref("zero") else {
        let KernelRef::Sort(nat) = kref("ℕ") else {
        let kref = |n: &str| {
        let limits = std::iter::successors(Some(sixteen), |it| Some(it * 4 / 5)).take(40);
        let ls = if l0 {
        let mut s = format!(
        let named = |(k, text)| (format!("lib.M{k}"), text);
        let names_one = |c: &Checked| {
        let nf = c.normal_form("ℕ.NoConfusion").expect("nf");
        let noconf = c
        let one = holder.and_then(|it| globals.def(it)).unwrap_or(d);
        let outer = cases(&|j| {
        let prim = c.prim.expect("prelude");
        let said = d.errors[0].message.finding();
        let src = format!(
        let src = format!(
        let src = format!(
        let src = format!(
        let suc_inj = c
        let terms = [Some(d.ty), d.body.term()].into_iter().flatten();
        let texts = files.flat_map(|it| std::fs::read_to_string(it.expect("a file").path()));
        let texts: Vec<(String, String)> = texts.enumerate().map(named).collect();
        let ts = c.globals.terms();
        let ty = |n: &str| c.ty(n).unwrap_or_else(|| panic!("no {n}"));
        let types = (d.sorts.iter().map(|s| s.elim_ty)).chain(d.cons.iter().map(|c| c.ctor_ty));
        let x = c.decls.iter().find(|d| d.name == "x").expect("x");
        let x = c.decls.iter().find(|d| d.name == "x").expect("x");
        let y = c.decls.iter().find(|d| d.name == "y").expect("y");
        let z = c.decls.iter().find(|d| d.name == "z").expect("z");
        let z = c.decls.iter().find(|d| d.name == "z").expect("z");
        let z = c.globals.lookup(&c.kernel_name("Two.z")).expect("Two.z");
        own.extend(roots.iter().map(|root| (*root, name.clone())));
        s
        s.push_str(" D\n");
        said.contains("whether the type of field 2 of constructor `c` depends on field 1 (`n`)"),
        self.app(h, &[a, x, y])
        self.con(self.prim.refl, &[])
        self.ts.add(Tm::Con(c, a))
        self.ts.add(Tm::DataTy(self.nat, self.ts.level_args(&[])))
        self.ts.add(Tm::Def(d, ls))
        self.ts.add(Tm::Lam(self.ts.name(n), b))
        self.ts.add(Tm::Pi(self.ts.name(n), a, b))
        self.ts.add(Tm::Type(self.ts.level(Level::constant(0))))
        self.ts.add(Tm::Var(Ix(depth - 1 - lvl)))
        self.ts.level_args(&[self.ts.level(Level::constant(0))])
        sixteen < eight * 24,
        ts.for_each_reachable(&[z], |_, node| {
        ts.for_each_reachable(&roots, |t, node| {
        wide < narrow + 128,
        with_checked(&src, |_| ());
        xs.iter().fold(f, |f, x| self.ts.add(Tm::App(f, *x)))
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
        })
        })
        })
        })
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
    // a mutual pair whose constructors have DEPENDENT fields with two or more fields after them:
    // a position that is not a dependent one with two or more fields after it has no helper
    // and past the step limit the declaration is REFUSED at its congruence, type and constructor admitted
    // at a small limit a generated definition is refused (named, a resource limit), the type and constructor admitted (the one
    // clause compiler through each sort's dependent constructor computes
    // constructor's index in the whole signature — `omk` is its third), the congruence states its
    // copy of it that was submitted stays in the arena, as a refused congruence's does; it is small,
    // each sort's own constructors get their tail helpers (keyed, like the congruences, by the
    // equations through them, another sort's helper is not the sort's, and an inversion by the
    // Every constructor's field levels are read before any comparison. So with a second constructor after the costly one, a limit that
    // measured: 113,918 → 1,772,109, 15.6 times, the growth of the field types with their
    // naming an indexed family's helper says why there is none
    // place in the chain included (the chain that only mentioned: 65 k → 707 k); a product would be tens of thousands of times
    // so the bound below is a sanity check)
    // stops the task that decides what depends on what stops it among the comparisons, and the refusal names one, whatever the limit.
    // what is not there says so
    /// (no two of its parts are alike, which would be one node)
    /// Each declaration's name, status and first message; the final tables' lengths at the end.
    ] {
    antt_terms::with_large_stack(move |_| {
    antt_terms::with_large_stack(move |_| {
    antt_terms::with_large_stack(move |_| {
    antt_terms::with_large_stack(move |_| {
    antt_terms::with_large_stack(move |_| {
    antt_terms::with_large_stack(move |_| {
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(!plain[0].contains("tail_mk"), "{}", plain[0]);
    assert!(!stopped_here.is_empty(), "no sampled limit stops that task");
    assert!(eight < 200_000, "8 chained fields generated {eight} steps");
    assert!(large < small * 5, "{small} steps at 100, {large} at 400");
    assert!(said.contains("steps"), "{said}");
    assert_eq!(
    assert_eq!(c.normal_form("t").ok().as_deref(), Some("suc zero"));
    assert_eq!(d_under(src(""), 3_000).0, crate::session::Status::Admitted);
    assert_eq!(plain, forms(with_field_type("F n")));
    assert_eq!(status, crate::session::Status::Rejected, "{said}");
    assert_ne!(two, src("abbrev "));
    crate::session::check_file_with(src, opts)
    emk : (a : A) → (b : B a) → C a b → Od A B C → Ev A B C
    estop : Ev A B C
    esuc  : Odd → Even
    ezero : Even
    f (suc n) = g n
    f : ℕ → ℕ
    f zero = h zero (λ x. x)
    fn app(&self, f: TmId, xs: &[TmId]) -> TmId {
    fn check(big: &str) -> Outcome {
    fn checked(n: usize) -> u64 {
    fn checked(n: usize) -> u64 {
    fn con(&self, c: ConRef, xs: &[TmId]) -> TmId {
    fn decl(n: usize) -> String {
    fn decl(n: usize) -> String {
    fn def(&self, d: DefId, l0: bool) -> TmId {
    fn generated(n: usize) -> u64 {
    fn id(&self, a: TmId, x: TmId, y: TmId) -> TmId {
    fn l0(&self) -> antt_terms::syntax::LevelArgs {
    fn lam(&self, n: &str, b: TmId) -> TmId {
    fn nat(&self) -> TmId {
    fn nest(head: &str, leaf: &str, depth: usize) -> String {
    fn pi(&self, n: &str, a: TmId, b: TmId) -> TmId {
    fn refl(&self) -> TmId {
    fn run(n: usize) -> std::time::Duration {
    fn ty0(&self) -> TmId {
    fn v(&self, depth: u32, lvl: u32) -> TmId {
    for (big, table) in [
    for (max_steps, said) in &stopped_here {
    for (node, name) in own {
    for d in globals.datas().iter().flatten() {
    for d in globals.defs().iter().flatten() {
    for n in 0..=7 {
    for r in globals.records().iter().flatten() {
    g (suc n) = f n
    g : ℕ → ℕ
    g zero = zero
    k1 : ℕ → ℕ
    k1 x = elim x as (λ _. M) [ zero ↦ zero | suc n ↦ n ]
    k2 : ℕ → ℕ
    k2 x = elim x as (λ _. M) [ zero ↦ zero | suc n ↦ n ]
    let (eight, sixteen) = (generated(8), generated(16));
    let (n, large_n) = (100, 400);
    let (narrow, wide) = (checked(2), checked(256));
    let (small, large) = (checked(100), checked(400));
    let (status, said) = d_under(src("abbrev "), 3_000);
    let (ts, mut held, mut own) = (globals.terms(), crate::hash::Map::new(), Vec::new());
    let (without, left_without) = check("");
    let c = crate::session::check_file(&src, antt_terms::StackBudget::UNLIMITED);
    let check = |folder: std::fs::DirEntry| {
    let cons: String = (0..2_000)
    let d_under = |src: String, max_steps: u64| {
    let folders = std::fs::read_dir(root.join("accept")).expect("the fixtures");
    let forms = |src: String| {
    let large_t = (0..3).map(|_| run(large_n)).min().expect("runs");
    let limits = antt_terms::store::Limits::on(antt_terms::StackBudget::UNLIMITED);
    let mut item = |name: &std::sync::Arc<str>, roots: Vec<TmId>, declared: bool| {
    let opts =
    let plain = forms(with_field_type("ℕ"));
    let refused = |max_steps: u64, n: usize, at_most: usize| {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../fixtures/surface");
    let said = refused(whole.generated.min(whole.elaboration) / 2, 200, 90_000);
    let small_t = (0..3).map(|_| run(n)).min().expect("runs");
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = src.to_string();
    let src = |mark: &str| {
    let stopped_here: Vec<(u64, String)> = (500..6_000)
    let two = src("abbrev ").replace(
    let whole = check_within(&decl(200), None)
    let with_field_type = |ty: &str| {
    M : Type 0
    M = ℕ
    nat: SortRef,
    omk : Ev A B C → (a : A) → (b : B a) → (c : C a b) → Od A B C
    osuc : Even → Odd
    prim: Prim,
    std::thread::scope(|s| {
    ts: &'t Terms,
    type Outcome = (Vec<(String, crate::session::Status, String)>, [usize; 4]);
    use crate::session::{CheckOptions, MemoryModules, check_modules};
    with_checked(&format!("{NAT}data D : Type 0 where\n{cons}"), |_| ());
    with_checked(&src, |_| ());
    with_checked(&src, |_| {});
    with_checked(&src, |c| {
    with_checked(&src, |c| {
    with_checked(&src, |c| {
    with_checked(&src, |c| {
    with_checked(&src, |c| {
    with_checked(&src, |c| {
    with_checked(&src, |c| {
    with_checked(NAT, |mut c| {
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
    });
    };
    };
    };
    };
    };
    };
    };
  a : ((ℕ → ℕ) → ℕ) → D h
  abbrev mutual
  b : D h → D h
  base : S¹
  cons : A → List A → List A
  cons : A → List A → List A
  cons : {{n : ℕ}} → A → Vec A n → Vec A (suc n)
  cons : {{n : ℕ}} → A → Vec A n → Vec A (suc n)
  cons : {{n : ℕ}} → A → Vec A n → Vec A (suc n)
  cons : {{n : ℕ}} → A → Vec A n → Vec A (suc n)
  cons : {{n : ℕ}} → A → Vec A n → Vec A (suc n)
  data Ev (A : Type 0) (B : A → Type 0) (C : (a : A) → B a → Type 0) : Type 0 where
  data Even : Type 0 where
  data Od (A : Type 0) (B : A → Type 0) (C : (a : A) → B a → Type 0) : Type 0 where
  data Odd : Type 0 where
  dyn : (X : Type ℓ) → X → Dyn
  inl : A → Sum A B
  inr : B → Sum A B
  just : A → Maybe A
  leaf : Tr A B
  leaf : Tree
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]
  mk : (a : A) → (b : B a) → C a b → T3 A B C
  mk : (a : A) → (b : B a) → C a b → T3 A B C
  mk : (a : A) → (b : B a) → C a b → T3 A B C
  nil  : List A
  nil  : List A
  nil  : Vec A zero
  nil  : Vec A zero
  nil  : Vec A zero
  nil  : Vec A zero
  nil : Vec A zero
  nl : L
  nl : L
  node : Tr A B → (a : A) → B a → Tr A B
  node : Tree → ℕ → Tree → Tree
  nothing : Maybe A
  p : (n : ℕ) → (v : Vec A n) → P A (sg n v)
  pair : (a : A) → B a → Sg A B
  pair : (a : A) → B a → Sg A B
  q : (a : A) → (b : B a) → (c : C a b) → Q A B C (mk a b c)
  qe : (a : A) → (b : B a) → (c : C a b) → (o : Od A B C) → QE A B C (emk a b c o)
  qo : (e : Ev A B C) → (a : A) → (b : B a) → (c : C a b) → QO A B C (omk e a b c)
  sg : (n : ℕ) → Vec A n → Sg A
  sup : (a : A) → (B a → W A B) → W A B
  sup : (a : A) → (B a → W A B) → W A B
  un : (a : A) → ℕ → ((x : A) → B a) → ℕ → Un A B
  where
  x : (ℕ → ℕ) → ℕ
  y : (ℕ → ℕ) → ℕ
  z : ℕ
  ◌∷◌ : ℕ → L → L
  ◌∷◌ : ℕ → L → L
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
#[ignore = "a minute or more: devloop.sh runs it without --landing"]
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
-- a tail helper by name: its application is what the equation types past a dependent field say
-- an infinitary field: both components under its binder
-- and it computes on refl to the constructor side's own component
-- below's head component at suc n is the recursion at n; rec is the step at the value and its memo
-- computes on refl
-- computes on refl
-- the levels: κ ⊔ ℓ_Y does not collapse (List at ℓ = 1, motive into Type 0: the memo is in Type 1)
-- the memo type unfolds along the recursion: P at one, then the memo at one
-- the step F n v H := n: `.1.0` is F at the tail's tail, i.e. its length
-- two recursive fields: four components, the non-recursive field contributes nothing
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! §6.7: the definitions derived per data type (elab/derived.rs), read back through the kernel.
/// `NoConfusion` converts, at variables, with the definition that has a case for each pair of constructors.
/// A `mutual` signature gets §6.7's four definitions PER SORT (each by that sort's own
/// A constructor whose fields form a DEPENDENCY CHAIN (each type depends on the previous field) once
/// A constructor's congruence costs the square of its field count — one goal-sized `J` motive
/// A derived definition whose terms do not fit the session's term arena is its declaration's refusal,
/// A limit that stops the comparisons is the data declaration's refusal, which names the two fields of the one under way. The answer does not
/// An implicit argument that only a stuck `NoConfusion` names is determined by it.
/// An indexed family's `Below` by name computes like the unindexed one: the record of the motive
/// and doubling the chain multiplies the cost by a bounded factor, not by a factorial.
/// apply them): injectivity and disjointness of ℕ's constructors from ℕ.no_confusion, and its
/// arena of 65,536 nodes that the test sets, and the generator builds it in no kernel task.
/// as a kernel task's would, so the file's verdict is that the run had too little memory and not
/// at every structural predecessor, the motive taking the predecessor's indices.
/// but for a sealed constant and the item that holds its body.
/// closed-term building for the tests below: variables by level under `depth` binders
/// compiler: the continuation handed to `Y.no_confusion` binds the field equations at the types the
/// computation on refl.
/// compute like ℕ's; and the course-of-values memo.
/// cost a product over the chain: matches §7's telescopic equality wrote every transported tail out,
/// does not depend on it, so `T.ap_mk` and `T.NoConfusion` have the normal forms that they have with `ℕ` written there.
/// each mentioning the previous once per remaining field, and eight such fields were refused at
/// eliminator, every other sort at the constant `Unit` motive with `tt` methods, as the spec
/// fall back to the type as written: at no limit are the definitions derived by another rule. A name for the type that does not unfold is a way
/// field's components under its binders), `Y.below` builds it from a step function and `Y.rec_below`
/// final tables are left as they were and the declarations that follow are admitted.
/// in the arena's words, and the file goes on. The error names the arena as the limit that was met,
/// its parameters, and the memo type lands in `Type (κ ⊔ ℓ_Y)`.
/// matches §7.7's injectivity step at a constructor with DEPENDENT fields, end to end through the clause
/// nested along the recursion; `Unit` at a constructor without recursive fields; an infinitary
/// No two loaded items hold one root, one node directly under a binder or one field's type, and a declaration's nodes are its own. So too of items that were made together,
/// of `P y` and `Y.Below P y` per recursive field `y` (flat across one constructor's fields,
/// One declaration whose terms do not fit the session's term arena is refused alone. The copy out of
/// per field — and no more.
/// recurses through it; all three take the declaration's level parameters and the motive's κ, then
/// referable as `Y.no_confusion` etc. (read-only, like a record's projection functions).
/// round.
/// says), so injectivity and disjointness of an `Even`/`Odd` pair's constructors follow and
/// tail helpers state, `J'` on the coherence rewrites through `Y.ap_c`, and the match computes —
/// that the text is at fault. The congruence of a constructor with 300 fields does not fit the
/// the chain is polynomial: eight fields are a few tens of thousands of steps,
/// The consequences matches §7.7 draws, written against the kernel directly (the way matches §7.7 itself will
/// the consumer of the derived definitions' shape, which no other test drives past a plain Σ.
/// the default step limit. Stated through the tail helpers
/// The kernel's steps for a recursive function with a clause for each constructor grow as their number does.
/// The ratio of processor times is a loose guard against the generator regressing (its time is in no step count).
/// The same consequences written in the surface language, where the derived definitions are
/// The steps of a proof that unfolds `NoConfusion` grow far more slowly than the number of constructors.
/// the task's scratch region (`crate::evacuate`) asks for the room before it writes anything, so the
/// What is derived for 2,000 constructors fits the default limit.
/// Which fields a constructor's later fields depend on is decided by conversion. `F n`, which computes to `ℕ`, mentions `n` and
/// §6.7's course-of-values equipment (GMM §4.2): `Y.Below` is the memo type — at `c z̄` the record
abbrev apO : (x y : Even) → Id {{0}} Even x y → Id {{0}} Odd (osuc x) (osuc y)
abbrev apS : (x y : ℕ) → Id {{0}} ℕ x y → Id {{0}} ℕ (suc x) (suc y)
abbrev atTwo : (P : ℕ → Type 0) → P (suc zero) → P zero → M P
abbrev atZero : (P : ℕ → Type 0) → ℕ.Below {{0}} P zero
abbrev belowHead : (n : ℕ) → Id {{0}} ℕ (ℕ.below {{0}} (λ _. ℕ) (λ m _. m) (suc n)).0 n
abbrev c : (m : Odd) → Id {{0}} (Id {{0}} Odd m m) (esucInj m m refl) refl
abbrev c : (m : ℕ) → Id {{0}} (Id {{0}} ℕ m m) (sucInj m m refl) refl
abbrev consCong : (x y : ℕ) → (l : L) → Id {{0}} ℕ x y → Id {{0}} L (x ∷ l) (y ∷ l)
abbrev d : (k : Even) → Even.NoConfusion {{0}} ℕ k k refl
abbrev d : (k : ℕ) → ℕ.NoConfusion {{0}} ℕ k k refl
abbrev double : ℕ → ℕ
abbrev esucInj : (m n : Odd) → Id {{0}} Even (esuc m) (esuc n) → Id {{0}} Odd m n
abbrev ezeroNotEsuc : (n : Odd) → Id {{0}} Even ezero (esuc n) → (R : Type 0) → R
abbrev four : ℕ
abbrev helpers : (ℕ → ℕ) × (ℕ → ℕ)
abbrev LB : (A : Type 1) → (List A → Type 0) → List A → Type 1
abbrev M : (ℕ → Type 0) → Type 0
abbrev moved : (A : Type 0) (B : A → Type 0) (C : (a : A) → B a → Type 0) (a a' : A) (b' : B a') (c' : C a' b') (e : Id {{0}} A a a') → B a
abbrev movedO : (A : Type 0) (B : A → Type 0) (C : (a : A) → B a → Type 0) (a : A) (b : B a) (c : C a b) → Id {{0}} (B a) (Od.tail_omk_1 A B C a a b c refl).0 b
abbrev movedRefl : (A : Type 0) (B : A → Type 0) (C : (a : A) → B a → Type 0) (a : A) (b : B a) (c : C a b) → Id {{0}} (B a) (moved A B C a a b c refl) b
abbrev osucInj : (m n : Even) → Id {{0}} Odd (osuc m) (osuc n) → Id {{0}} Even m n
abbrev Pairs : (A R : Type 0) (s t : D A) → Id (D A) s t → Type 0
abbrev sucInj : (m n : ℕ) → Id {{0}} ℕ (suc m) (suc n) → Id {{0}} ℕ m n
abbrev t : ℕ
abbrev t : ℕ
abbrev t : ℕ
abbrev t2 : ℕ
abbrev treeMemo : (P : Tree → Type 0) (l r : Tree) → P l → Tree.Below {{0}} P l → P r → Tree.Below {{0}} P r → Tree.Below {{0}} P (node l zero r)
abbrev two : ℕ
abbrev u : (R : Type 0) → Dec.NoConfusion {{0, 0}} ℕ R (yes zero) (yes zero) refl
abbrev unp : {{A : Type 0}} → (n : ℕ) → (v : Vec A n) → P A (sg n v) → Vec A n
abbrev unq : {{A : Type 0}} {{B : A → Type 0}} {{C : (a : A) → B a → Type 0}} → (a : A) → (b : B a) → (c : C a b) → Q A B C (mk a b c) → C a b
abbrev unqe : {{A : Type 0}} {{B : A → Type 0}} {{C : (a : A) → B a → Type 0}} → (a : A) → (b : B a) → (c : C a b) → (o : Od A B C) → QE A B C (emk a b c o) → C a b
abbrev unqo : {{A : Type 0}} {{B : A → Type 0}} {{C : (a : A) → B a → Type 0}} → (e : Ev A B C) → (a : A) → (b : B a) → (c : C a b) → QO A B C (omk e a b c) → C a b
abbrev v3 : Vec ℕ (suc (suc (suc zero)))
abbrev wMemo : (A : Type 0) (B : A → Type 0) (P : W A B → Type 0) (a : A) (f : B a → W A B) → ((b : B a) → P (f b)) → ((b : B a) → W.Below {{0}} A B P (f b)) → W.Below {{0}} A B P (sup a f)
abbrev x : Type 1
abbrev z : Type 1
abbrev z : Type 1
abbrev zeroNotSuc : (n : ℕ) → Id {{0}} ℕ zero (suc n) → (R : Type 0) → R
apO = Odd.ap_osuc
apS = ℕ.ap_suc
atTwo P p1 p0 = (p1 , (p0 , tt))
atZero P = tt
belowHead n = refl
c m = refl
c m = refl
consCong x y l e = L.ap_◌∷◌ x l y l e refl
const NAT: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc  : ℕ → ℕ\n";
d k = Even.diag {{0}} ℕ k
d k = ℕ.diag {{0}} ℕ k
data D (h : (n : ℕ) → (ℕ → ℕ) → ℕ) : Type 0 where
data Dyn {{ℓ}} : Type (ℓ + 1) where
data L : Type 0 where
data L : Type 0 where
data List (A : Type 0) : Type 0 where
data List {{ℓ}} (A : Type ℓ) : Type ℓ where
data Maybe {{ℓ}} (A : Type ℓ) : Type ℓ where
data P (A : Type 0) : Sg A → Type 0 where
data Q (A : Type 0) (B : A → Type 0) (C : (a : A) → B a → Type 0) : T3 A B C → Type 0 where
data QE (A : Type 0) (B : A → Type 0) (C : (a : A) → B a → Type 0) : Ev A B C → Type 0 where
data QO (A : Type 0) (B : A → Type 0) (C : (a : A) → B a → Type 0) : Od A B C → Type 0 where
data Sg (A : Type 0) (B : A → Type 0) : Type 0 where
data Sg (A : Type 0) : Type 0 where
data Sum {{ℓ₁ ℓ₂}} (A : Type ℓ₁) (B : Type ℓ₂) : Type (ℓ₁ ⊔ ℓ₂) where
data S¹ : Type 0 where
data T3 (A : Type 0) (B : A → Type 0) (C : (a : A) → B a → Type 0) : Type 0 where
data T3 (A : Type 0) (B : A → Type 0) (C : (a : A) → B a → Type 0) : Type 0 where
data T3 (A : Type 0) (B : A → Type 0) (C : (a : A) → B a → Type 0) : Type 0 where
data Tr (A : Type 0) (B : A → Type 0) : Type 0 where
data Tree : Type 0 where
data Un (A : Type 0) (B : A → Type 0) : Type 0 where
data Vec (A : Type 0) : ℕ → Type 0 where
data Vec (A : Type 0) : ℕ → Type 0 where
data Vec (A : Type 0) : ℕ → Type 0 where
data Vec (A : Type 0) : ℕ → Type 0 where
data Vec (A : Type 0) : ℕ → Type 0 where
data W (A : Type 0) (B : A → Type 0) : Type 0 where
data W (A : Type 0) (B : A → Type 0) : Type 0 where
double = ℕ.rec_below {{0}} (λ _. ℕ) (elim [ zero ↦ λ _. zero | suc k ↦ λ b. suc (suc b.0) ])
esucInj m n e = Even.no_confusion {{0}} (Id {{0}} Odd m n) (esuc m) (esuc n) e (λ e₁ α. e₁)
ezeroNotEsuc n e R = Even.no_confusion {{0}} R ezero (esuc n) e
f : {{R : Type 0}} → ((s t : ℕ) (e : Id ℕ s t) → ℕ.NoConfusion {{0}} R s t e) → ℕ
f k = zero
fn a_declaration_too_large_for_the_arena_leaves_the_room_to_those_after_it() {
fn a_dependent_field_chain_is_polynomial_not_a_product() {
fn a_derived_definition_too_large_for_the_arena_is_its_declarations_refusal() {
fn a_limit_met_while_deciding_what_a_field_depends_on_names_the_two_fields() {
fn a_mutual_signature_gets_no_confusion_per_sort() {
fn a_recursion_over_many_constructors_costs_their_number() {
fn a_use_of_no_confusion_costs_little_more_at_a_wide_type() {
fn an_implicit_argument_is_determined_through_a_stuck_no_confusion() {
fn below_is_the_course_of_values_memo() {
fn check_within(src: &str, steps: Option<u64>) -> Checked {
fn definitions_that_are_made_together_share_no_node_under_a_binder() {
fn derived_names_are_referable() {
fn each_item_has_its_own_nodes(globals: &antt_terms::Globals) {
fn indexed_below_computes() {
fn injectivity_at_a_dependent_constructor_elaborates_and_computes() {
fn many_constructors_fit_the_default_limit() {
fn no_confusion_converts_with_a_case_for_each_pair() {
fn no_confusion_gives_injectivity_and_disjointness_and_computes() {
fn shapes_of_the_derived_definitions() {
fn the_items_of_the_fixtures_have_their_own_nodes() {
fn the_shape_of_a_derived_definition_does_not_turn_on_how_a_field_type_is_spelled() {
fn what_is_derived_for_indexed_and_higher_types() {
fn wide_constructors_cost_the_square_of_their_fields() {
fn with_checked(src: &str, f: impl FnOnce(Checked) + Send + 'static) {
four = double two
g : ℕ
g = f (ℕ.no_confusion ℕ)
helpers = (k1, k2)
impl K<'_> {
infixr 5 ◌∷◌
infixr 5 ◌∷◌
inj : (a b : ℕ) → Id D (c0 a) (c0 b) → Id ℕ a b
inj a b refl = refl
LB A = List.Below {{1, 0}} A
M P = ℕ.Below {{0}} P two
mod _ (h : (n : ℕ) → (ℕ → ℕ) → ℕ) where
moved A B C a a' b' c' e = (T3.tail_mk_0 A B C a a' b' c' e).0
movedO A B C a b c = refl
movedRefl A B C a b c = refl
mutual
mutual
osucInj m n e = Odd.no_confusion {{0}} (Id {{0}} Even m n) (osuc m) (osuc n) e (λ e₁ α. e₁)
Pairs A R s = elim s as (λ s'. (t : D A) → Id (D A) s' t → Type 0) [ {outer} ]
record R (h : (n : ℕ) → (ℕ → ℕ) → ℕ) : Type 0 where
record Two (a : ℕ → ℕ) (b : ℕ → ℕ) : Type 0 where
same : (A R : Type 0) (s t : D A) (e : Id (D A) s t) → Id (Type 0) (D.NoConfusion {{0}} A R s t e) (Pairs A R s t e)
same A R s t e = refl
struct K<'t> {
sucInj m n e = ℕ.no_confusion {{0}} (Id {{0}} ℕ m n) (suc m) (suc n) e (λ e₁ α. e₁)
t = (Vec.below ℕ (λ n v. ℕ) (λ n v H. n) (suc (suc (suc zero))) v3).1.0
t = unq {{A = ℕ}} {{B = λ _. ℕ}} {{C = λ _ _. ℕ}} zero zero (suc zero) (q zero zero (suc zero))
t = unqo {{A = ℕ}} {{B = λ _. ℕ}} {{C = λ _ _. ℕ}} estop zero zero (suc zero) (qo estop zero zero (suc zero))
t2 = unqe {{A = ℕ}} {{B = λ _. ℕ}} {{C = λ _ _. ℕ}} zero zero (suc (suc zero)) (omk estop zero zero zero) (qe zero zero (suc (suc zero)) (omk estop zero zero zero))
treeMemo P l r pl bl pr br = (pl , bl , pr , br)
two = suc (suc zero)
u R = Dec.diag {{0, 0}} ℕ R (yes zero)
unp n v (p m w) = w
unq a b c (q a' b' c') = c'
unqe a b c o (qe a' b' c' o') = c'
unqo e a b c (qo e' a' b' c') = c'
use antt_terms::level::Level;
use antt_terms::syntax::{ConRef, DefId, Ix, SortRef, Terms, Tm, TmId};
use antt_text::names::Made;
use crate::elab::KernelRef;
use crate::session::{Checked, Prim, check_file};
v3 = cons (suc zero) (cons (suc (suc zero)) (cons zero nil))
wMemo A B P a f h t = (h , t)
x = Vec.NoConfusion {{0}}
y = ℕ.nope
z = Sg.tail_pair_0
z = Vec.tail_cons_0
zeroNotSuc n e R = ℕ.no_confusion {{0}} R zero (suc n) e
{cons}
{cons}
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
