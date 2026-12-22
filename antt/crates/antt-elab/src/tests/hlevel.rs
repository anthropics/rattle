










































































                "(p q : Path T t t) → Path (Path T t t) p q",
                "IsProp (Path T t t)",
                "IsSet (Z (next row))",
                "IsSet (Z (record { Of = T; More = Z row }))",
                "{goal}: {said}"
                a_call,
                abbrev along : {A B : Type 0} (to : A → B) (from : B → A) → ((x : A) → Path A (from (to x)) x) → Has B → Has A\n\
                abbrev El : ℕ → Type 0\nEl zero = T\nEl (suc n) = El n × El n\n\naxiom El_set : (n : ℕ) → IsSet (El n)\n\n\
                abbrev First : Type 0 → Type 0 → Type 0\nFirst A B = A\n\nabbrev D : Type 0\nD = L (M T)\n\n\
                abbrev found : Has Four\nfound = hlevel (of_nat, of_pair, along)\n";
                abbrev of_nat : Has ℕ\nof_nat = record { is = tip }\n\n\
                abbrev of_pair : {A B : Type 0} → Has A → Has B → Has (A × B)\nof_pair p q = record { is = fork p.is q.is }\n\n\
                abbrev row : Row\nrow = record { Of = T; More = T }\n\nabbrev next : Row → Row\nnext r = record { Of = r.Of; More = Z r }\n\n\
                along to from back q = record { is = q.is }\n\n\
                axiom aside : (A : Type 0) → IsSet (M T) → IsSet (L A)\n\n\
                axiom by_any : (A : Type 0) → Coded A → IsProp (P zero)\n";
                axiom by_second : (A : Type 0) → M A → IsSet (First T A)\naxiom m : M ℕ\n\n\
                axiom Fam_prop : (n : ℕ) → IsProp (Fam n)\n\n\
                axiom N {ℓ} : Type ℓ → Type ℓ\naxiom N_set {ℓ} : (A : Type ℓ) → IsSet A → IsSet (N A)\n";
                axiom next_set : (r : Row) → IsSet (Z (next r))\n\n\
                axiom plain2 : (A B : Type 0) → Coded A → Coded B → Coded (J A B)\n\
                axiom twofold : {A : Type 0} → IsSet A → IsSet (L (L A))\naxiom M_set : {A : Type 0} → IsSet A → IsSet (M A)\n\
                found : IsProp (Fam zero)\nfound = hlevel Fam_prop\n";
                record Has (A : Type 0) : Type 0 where\n  is : Form\n\nrecord Four : Type 0 where\n  a : ℕ\n  b : ℕ\n  c : ℕ\n  d : ℕ\n\n\
                record Row : Type 1 where\n  Of : Type 0\n  More : Type 0\n\naxiom Z : Row → Type 0\n\n\
                said.contains("list the lemma applied"),
             axiom dec_by : {{A B : Type 0}} (to : A → B) (from : B → A) → ((x : A) → Path A (from (to x)) x) → Dec B → Dec A\n\n\
             record Wide (R : Type 0) : Type 0 where\n{first}{fields}\n"
            "((A : Type 0) → IsSet (List A) → IsSet A) → IsSet (S zero)",
            "((n : ℕ) → IsSet (S n)) → IsSet (Mixed × Large)",
            "((x y : S zero) → Dec (Path (S zero) y x)) → Discrete (S zero)",
            "(A : Type 0) → Coded A → (a b : List A) → IsProp (Path (List A) a b)",
            "(A : Type 0) → Coded A → IsSet (List A × List ℕ)",
            "(A : Type 0) → Discrete A → Discrete (List (A × ℕ × A))",
            "(A : Type 0) → IsProp A → (a b : A) → IsSet (Path A a b)",
            "(A : Type 0) → IsSet A → IsSet (Dec A) × IsSet (Prim.Derive.Or A ℕ)",
            "(A : Type 0) → IsSet A → IsSet (List A)",
            "(A : Type 1) (B : A → Type 0) → IsProp A → ((a : A) → IsProp (B a)) → IsProp ((a : A) × B a × A)",
            "(A : Type 1) (B : A → Type 0) → IsSet A → IsSet (Tree A B)",
            "(A : Type 1) → IsSet A → IsSet (High A)",
            "(a b : Color) → IsProp (Path Color a b)",
            "(a b : List (ℕ × List ℕ)) → IsProp (Path (List (ℕ × List ℕ)) a b)",
            "(a b : List Ord) → IsProp (Path (List Ord) a b)",
            "(a b : Ord) → Dec (Path Ord a b)",
            "(a b : ℕ × List ℕ × ℕ) → IsProp (Path (ℕ × List ℕ × ℕ) a b)",
            "(B : ℕ → Type 0) → ((n : ℕ) → IsSet (B n)) → IsSet (W ℕ (λ a. W ℕ (λ b. W ℕ (λ c. List (W ℕ B)))))",
            "(F : ℕ → Type 0) → ((n : ℕ) → Coded (F n)) → Coded (Dep F)",
            "(i : 𝕀) → ((A B : Type 0) (p : Path (Type 0) A B) → IsSet (On p i)) → (C E : Type 0) (q : Path (Type 0) C E) → IsSet ({its})"
            "(n : ℕ) (x y : P n × P n × P n) → Path (P n × P n × P n) x y",
            "(n : ℕ) → (x y : P (suc n)) → Path (P (suc n)) x y",
            "(n : ℕ) → IsProp (P n × One × P n)",
            "(n : ℕ) → ∥ ℕ ∥₁ → P n → P n × P n × P n",
            "(N {}zero{} zero)",
            "(P_prop, Q_prop)",
            "(suc ".repeat(i % 20),
            "({} : Type 0) (c : (A : Type 0) → List A → Coded A) → {} → Coded ({})",
            ")".repeat(i % 20)
            "= (hlevel, hlevel)",
            "= (hlevel, hlevel, hlevel, hlevel)",
            "= hlevel (by_a_path, to_a_path)".to_string(),
            "= hlevel (by_both, both_by)".to_string(),
            "= hlevel (coded_result, coded_unit, coded_by)",
            "= hlevel (hedberg, set_dec)",
            "= hlevel (List_set, ℕ_set, P_prop, Q_prop)",
            "= hlevel (prop_coded, coded_list, coded_pair, coded_nat, P_prop)",
            "= hlevel (set_dec, hedberg)",
            "= hlevel (two_r, two_l, two)",
            "= hlevel beta".to_string(),
            "= hlevel lends_by_cases".to_string(),
            "= hlevel mints".to_string(),
            "= hlevel P_prop",
            "= hlevel",
            "= Large.discrete_by_fields",
            "= Large.set_by_fields",
            "= List.set_by_fields",
            "= Mixed.set_by_fields",
            "= Ord.discrete_by_fields",
            "= λ _. found",
            "a = a",
            "a b = hlevel (coded_set, coded_list, coded_pair, coded_nat)",
            "a b = hlevel (coded_set, codes)",
            "a b = hlevel (ℕ_set, List_set)",
            "a b = hlevel",
            "a b = hlevel",
            "A B h = hlevel",
            "A B h k = hlevel",
            "A c = hlevel (coded_set, coded_list, coded_nat, c)",
            "A c a b = hlevel (coded_set, List_set)",
            "A d = hlevel",
            "A h = (hlevel, hlevel)",
            "A h a b = hlevel",
            "A s = hlevel (sum_set, ℕ_set)",
            "aside, M_set, T_set",
            "At (suc zero)",
            "At' {A = IsSet (List ℕ)} (hlevel (List_set, ℕ_set)) → At' {A = IsSet (List ℕ)} (List_set ℕ_set)",
            "axiom N : ℕ → ℕ → ℕ\naxiom P_dec : (n : ℕ) → Dec (P n)\naxiom dec_pair : {{A B : Type 0}} → Dec A → Dec B → Dec (A × B)\n\
            "B h = hlevel (W_set, List_set, ℕ_set)",
            "cannot be decided",
            "Coded (List ((n : ℕ) × (P n × P n × P n)))",
            "Coded (ℕ × ℕ × ℕ)",
            "Coded Color",
            "d = hlevel hedberg",
            "d = hlevel list_dec",
            "Discrete (S zero) → Discrete (List (List (S zero)))",
            "Discrete (S zero) → Discrete (ℕ × List ℕ × ℕ) → Discrete Large",
            "Discrete (S zero) → IsSet (List (S zero))",
            "Discrete (S zero)",
            "Discrete Large",
            "Discrete Ord",
            "El_set",
            "F c = hlevel codes",
            "flip = hlevel",
            "h = hlevel S_prop",
            "h = hlevel",
            "h = hlevel".to_string(),
            "IsProp (Ap (Lm (λ n. Ap n n)) (Lm (λ n. Ap n n)))",
            "IsProp (At2 ℕ (suc zero))",
            "IsProp (Fr (Up ((C : Type 0) → IsProp (Fr C) → IsProp C)))",
            "IsProp (P zero × P zero) → IsProp (S zero)",
            "IsProp",
            "IsSet ((n : ℕ) × (p : P n) × Q n p × (ℕ → List ℕ))",
            "IsSet ((n : ℕ) × S n) → IsSet ((n : ℕ) × At' n) → IsSet Mixed",
            "IsSet (S zero) → Discrete (S zero × ℕ)",
            "IsSet (S zero) → IsSet (ℕ × List ℕ × ℕ) → IsSet Large",
            "IsSet (S zero)",
            "IsSet (Up' List (Up' List ℕ)) × IsSet (El (suc (suc zero)))",
            "IsSet ℕ × IsSet Ord × IsSet Small × IsSet Empty",
            "m = hlevel (by_a_mark, m)".to_string(),
            "Mark (List ℕ) → Coded (List ℕ)",
            "n = hlevel (P_prop, One_prop)",
            "n = hlevel P_prop",
            "n h p = ∥∥₁_rec (hlevel P_prop) (λ _. (p, p, p)) h",
            "N_set, T_set",
            "next_set",
            "nothing proves `(x : Ord) → (y : Ord) → Dec",
            "nothing proves `Discrete (S 0)`",
            "nothing proves",
            "nothing proves",
            "Path (Coded (Color × Wrap ℕ)) found (coded_pair coded_color (λ _. coded_by ℕ coded_nat (elim [ wrap n ↦ n ]) (λ n. wrap n) (elim [ wrap n ↦ λ _. wrap n ])))",
            "Q (N {} {}) f{}",
            "s = hlevel (hedberg, set_dec)",
            "T_set",
            "Two (List (List (List ℕ))) (List (List (List (List ℕ))))",
            "twofold, M_set, T_set",
            "{goal}: {steps} {said}"
            "{said}"
            "{said}"
            "{} c {} = hlevel (both3, plain2, {})",
            &named as &dyn Fn(usize) -> String,
            ("IsProp", "(pair_prop, P_prop)"),
            ("IsProp", "P_prop"),
            ("IsSet", "P_prop"),
            (1..n).fold("A0".to_string(), |rest, i| format!("J A{i} ({rest})"))
            );
            .expect("a limit that stops it");
            20_000, 14_000, 10_000, 7_000, 5_000, 3_500, 2_500, 1_700, 1_200,
            [
            [
            ["IsSet (El (suc n))", "IsSet (El n × El n)"],
            ["IsSet (L (First ℕ (M T)))", "IsSet (L ℕ)"],
            ["IsSet (L D)", "IsSet (L (L (M T)))"],
            ["IsSet (N (First T ℕ))", "IsSet (N T)"],
            ],
            ],
            assert!(steps < 20_000, "{goal}, {named}: {steps}");
            assert_eq!(
            assert_eq!(d.status, Status::Rejected);
            assert_eq!(status == Status::Admitted, admitted, "{goal}: {said}");
            assert_eq!(status, Status::Admitted, "{goal}, {named}: {said}");
            assert_eq!(status, Status::Admitted, "{goal}: {said}");
            assert_eq!(status, Status::Admitted, "{said}");
            crate::session::check_file_with(text, crate::session::CheckOptions::under(limits))
            each(&|i| format!("A{i}"), " "),
            each(&|i| format!("A{i}"), " "),
            each(&|i| format!("c A{i} l{i}"), ", ")
            each(&|i| format!("List A{i}"), " → "),
            each(&|i| format!("l{i}"), " "),
            false,
            format!("{:?}", d.notes)
            glued_with_lines(g),
            goal.contains("Vec"),
            i - 1
            let (goal, proof) = (format!("{goal} (Wide ℕ)"), format!("= hlevel {list}"));
            let (status, said, _) = told(&goal, &format!("n = hlevel {list}"));
            let (status, said, _) = told_after(more, &goal, &format!("n t = hlevel ({list})"));
            let (status, said, steps) = told_after(&record(n, "", field), &goal, &proof);
            let (status, said, steps) = told_after(more, &goal, &proof);
            let a_call = goal.ends_with("(El zero)") || goal.ends_with("(First T ℕ)");
            let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
            let d = (c.decls.iter().find(|d| d.name == "it")).expect("a report");
            let goal = format!("(n : ℕ) (t : T) → {goal}");
            let goal = format!("(n : ℕ) → {says} ({ty})");
            let limits = antt_terms::store::Limits::on(stack).with_max_steps(steps);
            let proof = format!("A h = let X : Type 0 = {named} in hlevel");
            normal_with_lines(g).expect("it unfolds"),
            number((i - 1) / 20),
            number(i - 1),
            said.contains("has an index"),
            said.contains("nothing proves") && said.contains(left),
            said.contains(words) && steps < 30_000,
            steps
            true,
            true,
            true,
            true,
            true,
         abbrev at : ℕ → Three\nat n = three zero (record {{ x = n; y = cons n nil; z = small }}) tt stop\n\n\
         abbrev dec : Discrete Three\ndec = hlevel\n\nabbrev says : {{A : Type 0}} → Dec A → ℕ\nsays = elim [ yes _ ↦ suc zero | no _ ↦ zero ]\n\n\
         abbrev decided : Dec (Coded_by Four)\ndecided = hlevel (dec_of, of_nat, of_pair, along)\n"
         axiom hedberg : {{A : Type 0}} → Discrete A → IsSet A\naxiom set_dec : {{A : Type 0}} → IsSet A → Discrete A\n\
         axiom list_dec : {{A : Type 0}} → Discrete A → Discrete (List A)\n"
         data Three : Type 0 where\n  three : ℕ → Pt → Unit {{0}} → Three → Three\n  stop : Three\n\n\
        "(P zero × P zero) × S zero",
        ")".repeat(23)
        "At' (List.set_by_fields Ord (Ord.set_by_fields ℕ.set_by_fields))"
        "axiom point : T → IsProp T\naxiom once : ((x y : T) → T → Path T x y) → Discrete T\n";
        "both, by_1, by_0, by_2, by_k",
        "by_k, by_2, by_0, by_1, both",
        "dbl (".repeat(23),
        "IsProp (Dear ({}suc zero{}))",
        "Of a b c d × Of b c d a",
        "Of a b c d",
        "Of b c d a × Of a b c d",
        "S zero × (P zero × P zero)",
        "S zero",
        "{DATA}
        "{more}\nrecord Coded_by (A : Type 0) : Type 0 where\n  by : Form\n\nabbrev dec_of : {{A : Type 0}} → Has A → Dec (Coded_by A)\ndec_of h = yes (record {{ by = h.is }})\n\n\
        "{more}abbrev First : Type 0 → Type 0 → Type 0\nFirst A B = A\n\naxiom dropped : (A B : Type 0) → Coded B → Coded (First A B)\n"
        "{SETS}\nrecord Pt : Type 0 where\n  x : ℕ\n  y : List ℕ\n  z : Small\n\n\
        "{steps} {said}"
        "{steps}: the goal is to pass a call's ceiling"
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        ("(a : S n) → Path (S n) a a", "IsSet (S n)`"),
        ("(A : Type 0) → A × A → A × A", false),
        ("(A : Type 0) → IsProp (IsProp A → A × A)", "A = hlevel"),
        ("(A : Type 0) → Type 0 → Type 0", false),
        ("(a b : Pt) → Dec (Path Pt a b)", "a = hlevel"),
        ("(a b : Pt) → Dec (Path Pt a b)", "a b = hlevel"),
        ("(k : ℕ) → P k → S k", "`(x : ℕ) → IsProp (S x)`"),
        ("(n : ℕ) → Dec (Path Three (at n) stop)", "n = hlevel"),
        ("(n : ℕ) → IsProp ((k : ℕ) → F k)", true),
        ("(n : ℕ) → IsProp (R n)", "n = hlevel (P_prop, Q_prop)"),
        ("(n : ℕ) → IsProp (R n)", "n x y = hlevel (P_prop, Q_prop)"),
        ("(n : ℕ) → IsProp (Wrap (P n))", "n = hlevel P_prop"),
        ("(n : ℕ) → IsSet (R n)", "= hlevel (Q_prop, P_prop)"),
        ("(One → IsProp One) → IsProp One", "h = hlevel again"),
        ("(p : P zero) → P zero", "p = hlevel p"),
        ("(s : record { T : Type 0 }) → s.T → s.T", true),
        ("(T : ℕ → Type 0) → IsProp (T (g zero))", false),
        ("(x y : P zero) → Path (P zero) x y", "= hlevel P_prop"),
        ("At zero", "= hlevel keeps".to_string()),
        ("At2 ℕ zero", "= hlevel renews".to_string()),
        ("Both (λ _. zero) (λ _. zero)", "= hlevel both_alike"),
        ("by_second, m", false, ["IsSet (First T ℕ)", "IsSet T"]),
        ("Coded (Dec (P zero))", "= hlevel codes"),
        ("Coded (Is zero zero)", "codes", "Coded (Is 0 0)"),
        ("Coded (List ℕ)", "(coded_by, coded_sum)", "Coded (List ℕ)"),
        ("Coded (R zero)", "= hlevel coded_again".to_string()),
        ("Coded (Result Bad ℕ ⊎ ℕ)", all, "Coded (ℕ → ℕ)"),
        ("Coded (S zero)", format!("= hlevel {list}")),
        ("Coded (Wrap (List Bad))", all, "Coded (ℕ → ℕ)"),
        ("Coded Bad", "(facts_coded, codes)", "Coded (ℕ → ℕ)"),
        ("Coded Bad", "codes", "Coded (ℕ → ℕ)"),
        ("Coded Basket", "= hlevel (coded_result, codes)"),
        ("Coded Basket", "= hlevel (result_set, codes)"),
        ("Coded Basket", "= hlevel codes"),
        ("Coded Circle", "codes", "Coded Circle"),
        ("Coded Color", "= hlevel codes"),
        ("Coded Void", "= hlevel codes"),
        ("Coded ℕ → Coded (List ℕ)", "c = hlevel (dropped, c)"),
        ("Coded ℕ → IsProp (P zero)", "c = hlevel (by_any, c)"),
        ("Coded ℕ", "= hlevel by_a_name".to_string()),
        ("Coded ⊥", "(coded_by, coded_sum)", "Coded ⊥"),
        ("Dec (S zero)", "= hlevel", "The goal is `Dec (S 0)`"),
        ("Discrete Ord", "= hlevel", "nothing proves `Discrete Ord`"),
        ("Discrete", "List A"),
        ("Discrete", "OneAndMore A"),
        ("El_set", false, ["IsSet (El zero)", "IsSet T"]),
        ("Id ℕ (says (dec (at zero) (at (suc zero)))) zero", "= refl"),
        ("Id ℕ (says (dec (at zero) (at zero))) (suc zero)", "= refl"),
        ("IsProp (F zero)", true),
        ("IsProp (Far zero)", "= hlevel by_a_record".to_string()),
        ("IsProp (G S zero)", "= hlevel (there, back)".to_string()),
        ("IsProp (Id ℕ (g zero) zero)", false),
        ("IsProp (S (suc zero))", "= hlevel (S_up, S_two)"),
        ("IsProp (S (suc zero))", "= hlevel brings".to_string()),
        ("IsProp (S zero)", "= hlevel by_the_next".to_string()),
        ("IsProp (S zero)", "= hlevel S_up".to_string()),
        ("IsProp (S zero)", "= hlevel step".to_string()),
        ("IsProp (X T (ℕ → IsProp T))", "alone', lent"),
        ("IsProp (X T H)", "plain, given, foo"),
        ("IsProp (X T T × T)", "both, by_set, direct, foo, hedberg"),
        ("IsProp (¬ ℕ × ∥ ℕ ∥₁ × ⊥ × Unit {0})", "= hlevel"),
        ("IsProp Color", "codes", "IsProp Color"),
        ("IsProp Ord", "IsProp Ord"),
        ("IsProp Void", "= hlevel"),
        ("IsSet (F zero × Unit {0})", true),
        ("IsSet (List (S zero))", "= hlevel lends".to_string()),
        ("IsSet (List Shut)", "IsSet Shut"),
        ("IsSet (S zero)", format!("= hlevel {list}")),
        ("IsSet (Up' List (S zero))", "IsSet (S 0)"),
        ("IsSet (Vec zero)", "IsSet (Vec 0)"),
        ("IsSet Circle", "P_prop", "IsSet Circle"),
        ("IsSet Color", "= hlevel sum_set"),
        ("IsSet Mixed", "(x : ℕ) → IsSet (S x)"),
        ("IsSet Small", "= Small.set_by_fields"),
        ("IsSet", "A × List A"),
        ("IsSet", "List (List A)"),
        ("IsSet", "List A"),
        ("IsSet", "OneAndMore A"),
        ("Mk (((ℕ × ℕ) × ℕ) × ℕ)", "= hlevel (mk_pair, mk_nat)"),
        ("P n × ℕ × P n", "`IsProp ℕ`"),
        ("Path (List (S n)) nil nil", "`IsSet (S n)`"),
        ("St {0} ℕ", "= hlevel climbs".to_string()),
        ("Two (List ℕ) ℕ", "= hlevel (twin, halves)".to_string()),
        ("ℕ → (ℕ → IsProp One) → IsProp One", "= hlevel"),
        (&apart, "Dec", "(dec_by, dec_pair, P_dec)"),
        (d.status, said, d.steps.elaboration)
        )
        )
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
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
        .collect();
        .collect();
        .into_iter()
        .map(|a| format!("axiom M{a} : ℕ → Type 0\n"))
        .map(|n| format!("let y{n} : ℕ = op (op y{m} a) (op a y{m}) in ", m = n - 1))
        .map(|steps| {
        // (`IsSet T` fails while `Discrete T` is under way, and not afterward)
        // (a hypothesis that says a level, and one that ends in `Dec`)
        // (a listed lemma goes first)
        // (a premise on other terms that is at hand; a part that is evidence for a later one)
        // (a statement of a library's own, by its lemmas)
        // (the statement written out, at a constructor)
        // (written out; and waiting for the goal)
        // a listed lemma goes first
        // its statement: a premise for each constructor, of the sorts that are reached, that has a field which does not recur
        0 => apart(i),
        [
        ]
        ]
        ] {
        _ => format!(
        assert!(
        assert!(
        assert!(said.contains("`hlevel` proves `IsProp T`"), "{said}");
        assert!(said.contains("Not every way was tried: `S_prop`"), "{said}");
        assert!(said.contains("nothing proves"), "{said}");
        assert!(said.contains(&format!("nothing proves `{left}`")), "{said}");
        assert!(said.contains(&format!("nothing proves `{left}`")), "{said}");
        assert!(status == wanted && steps < 100_000, "{steps}: {said}");
        assert!(steps < 20_000, "{goal}: {steps}");
        assert!(steps < 300_000, "{goal}: {steps}");
        assert!(steps < 500_000, "{steps}");
        assert!(steps < 500_000, "{steps}: {said}");
        assert!(steps < 50_000, "{steps}");
        assert!(steps(200) < 3 * steps(100), "{goal}");
        assert_eq!(
        assert_eq!(notes.contains("`unfolding F`"), asks, "{goal}: {notes}");
        assert_eq!(notes.contains("unfolding"), asks, "{goal}: {notes}");
        assert_eq!(status == Status::Admitted, admitted, "{goal}: {said}");
        assert_eq!(status, Status::Admitted, "{goal}: {said}");
        assert_eq!(status, Status::Admitted, "{goal}: {said}");
        assert_eq!(status, Status::Admitted, "{goal}: {said}");
        assert_eq!(status, Status::Admitted, "{goal}: {said}");
        assert_eq!(status, Status::Admitted, "{goal}: {said}");
        assert_eq!(status, Status::Admitted, "{said}");
        assert_eq!(status, Status::Admitted, "{said}");
        assert_eq!(status, Status::Admitted, "{said}");
        assert_eq!(status, Status::Admitted, "{said}");
        assert_eq!(status, Status::Admitted, "{said}");
        assert_eq!(status, Status::Admitted, "{said}");
        assert_eq!(status, Status::Admitted, "{said}");
        assert_eq!(status, Status::Admitted, "{shown}: {said}");
        assert_eq!(status, Status::Admitted, "{ty}: {said}");
        assert_eq!(status, Status::Rejected);
        assert_eq!(status, Status::Rejected, "{ty}");
        assert_eq!(Vec::from_iter(lost), [""; 0]);
        before += &format!("abbrev T{n} : Type 0\nT{n} = T{m} × (ℕ → T{m}) × T{m}\n");
        c.decls[1].errors[0].kind.clone()
        for (says, list) in [
        for goal in goals {
        for named in [ty, "List A", "A"] {
        format!(
        format!(
        let (_, said, _) = told(&format!("IsProp ({ty})"), "= hlevel (S_prop, P_prop)");
        let (_, said, _) = told(goal, "A x = hlevel (P_prop, coded_nat)");
        let (_, said, steps) = told(goal, &proof);
        let (_, said, steps) = told_after(&more, goal, proof);
        let (_, said, steps) = told_after(DATA, goal, &format!("= hlevel {list}"));
        let (_, said, steps) = told_after(SETS, goal, "= hlevel");
        let (lines, shown) = lines_and_text(&shown);
        let (status, said, _) = told(&format!("Coded ({ty})"), &format!("= hlevel {list}"));
        let (status, said, _) = told(&goal, "n = hlevel (P_prop, List_set)");
        let (status, said, _) = told(goal, "s x = hlevel x");
        let (status, said, _) = told(goal, proof);
        let (status, said, _) = told_after(&more, "Coded ℕ → Coded (List ℕ)", &proof);
        let (status, said, _) = told_after(&more, goal, proof);
        let (status, said, _) = told_after(&more, goal, proof);
        let (status, said, _) = told_after(before, &goal, "a b c d h = hlevel (rot, of_prop)");
        let (status, said, _) = told_after(before, goal, &format!("= hlevel ({list})"));
        let (status, said, _) = told_after(before, goal, &format!("n f p = hlevel ({list})"));
        let (status, said, _) = told_after(DATA, goal, proof);
        let (status, said, _) = told_after(more, &goal, "i h C E q = hlevel h");
        let (status, said, _) = told_after(SETS, goal, proof);
        let (status, said, _) = told_under(&lines, SETS, &format!("{goal} → {shown}"), "a = a");
        let (status, said, steps) = told(&goal, "= hlevel");
        let (status, said, steps) = told(&goal, "n = hlevel (pair_prop, twice, P_prop)");
        let (status, said, steps) = told_after(&before, goal, "= hlevel P_prop");
        let (status, said, steps) = told_after(more, &goal, &proof);
        let c = (ladder.find(|c| c.decls[0].status == Status::Rejected))
        let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
        let c = check_file(&text(goal), stack);
        let c = crate::session::check_file_with("", crate::session::CheckOptions::on(stack));
        let d = (c.decls.iter().find(|d| d.name == "it")).expect("a report");
        let each = |f: &dyn Fn(usize) -> String, by| (0..n).map(f).collect::<Vec<_>>().join(by);
        let fields: String = (0..n).map(|i| format!("  f{i} : {}\n", field(i))).collect();
        let g = &c.decls.last().expect("t").goals[0];
        let goal = "(n : ℕ) → ((k : ℕ) → P k → K2 k) → ((k : ℕ) → P k) → K n";
        let goal = format!(
        let goal = format!(
        let goal = format!("(A : Type 0) → Discrete A → Discrete {}", nest(first));
        let goal = format!("(A : Type 0) → {fact} A → {fact} ({ty})");
        let goal = format!("(a b c d : ℕ) → Rot d a b c → IsProp ({ty})");
        let goal = format!("(n : ℕ) → IsProp ({ty})");
        let goal = format!("(n : ℕ) → {says} {ty}");
        let lost = antt_tactics::lemmas_named().filter(|it| c.globals.lookup(it).is_none());
        let m = n - 1;
        let mut ladder = [
        let notes = antt_terms::with_large_stack(move |_| {
        let notes: String = d.notes.iter().map(|it| format!(" {}", it.1)).collect();
        let proof = format!(
        let proof = format!("c = hlevel ({long}{a}, {long}{b}, c)");
        let said = d.errors.first().map(|e| e.message.to_string());
        let said = said.unwrap_or_default() + &notes;
        let src = format!("{PRE}\n{before}\nit : {goal}\nit = hlevel\n");
        let steps = |n| {
        shown[0],
        status == Status::Admitted && steps < 1_000_000,
        steps
        steps > 10_000_000,
        }
        }
        }
        });
        });
        };
    );
    );
    );
    );
    );
    );
    );
    );
    // (`K1 n` is first met while `K0 n`, which it needs, is under way)
    // (a goal that was met under the binders is not held against a later one)
    // (a listed hypothesis carries a statement along a retract)
    // (a premise that binds a path's ends anew is a step down once)
    // (a row of steps across is tried again where its goals are bound)
    // (also as the premise of a decision)
    // (an earlier field is a hypothesis of the later ones: that is found in a row)
    // (two lemmas whose names read alike once they are cut short)
    // (what the goal does not show; and a conclusion that has computed)
    // (written out, `b30` has 2³⁰ leaves)
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    antt_terms::with_large_stack(move |_| {
    antt_terms::with_large_stack(|stack| {
    assert!(
    assert!(
    assert!(said.contains("a definition of its own"), "{said}");
    assert!(said.contains("Not every way was tried: `S_up`"), "{said}");
    assert!(said.contains("nothing proves `Coded (S 0)`"), "{said}");
    assert!(said.contains("nothing proves") && steps < 30_000, "{said}");
    assert!(said.contains("nothing proves"), "{said}");
    assert!(said.contains("nothing proves"), "{said}");
    assert!(said.contains("nothing proves"), "{said}");
    assert!(steps < 100_000, "{steps}");
    assert!(steps < 500_000, "{steps}");
    assert!(steps < 50_000, "{steps}");
    assert!(steps(16) < 4 * steps(8));
    assert_eq!(
    assert_eq!(crate::elab::TACTIC_STEPS, antt_tactics::CEILING);
    assert_eq!(said, crate::elab::error::ElabErrorKind::DependsOnUnadmitted);
    assert_eq!(status, Status::Admitted, "{said}");
    assert_eq!(status, Status::Admitted, "{said}");
    assert_eq!(status, Status::Admitted, "{said}");
    assert_eq!(status, Status::Admitted, "{said}");
    assert_eq!(status, Status::Admitted, "{said}");
    assert_eq!(status, Status::Admitted, "{said}");
    assert_eq!(status, Status::Admitted, "{said}");
    assert_eq!(status, Status::Admitted, "{said}");
    assert_eq!(status, Status::Admitted, "{said}");
    assert_eq!(status, Status::Admitted, "{said}");
    assert_eq!(status, Status::Admitted, "{said}");
    assert_eq!(status, Status::Admitted, "{said}");
    assert_eq!(status, Status::Admitted, "{said}");
    assert_eq!(status, Status::Admitted, "{said}");
    assert_eq!(told_after(more, goal, "= found").0, Status::Admitted);
    assert_ne!(status, Status::Admitted);
    before.extend(pairs().map(|(a, b)| format!("axiom m{a}{b} : (n : ℕ) → M{a} n → M{b} n\n")));
    for (a, b) in [(1, 2), (2, 1)] {
    for (fact, ty) in [
    for (field, goal, list) in [
    for (first, wanted) in [("ℕ", Status::Admitted), ("(ℕ → A)", Status::Rejected)] {
    for (goal, admitted) in [
    for (goal, asks) in [
    for (goal, left) in [
    for (goal, list) in [
    for (goal, list, left) in [
    for (goal, proof) in [
    for (goal, proof) in [
    for (goal, proof) in [
    for (goal, proof) in [
    for (goal, proof) in [
    for (goal, proof) in [
    for (goal, proof, words) in [
    for (list, admitted, goals) in [
    for (says, ty) in [("IsProp", &deep), ("IsSet", &deep), ("IsProp", &row)] {
    for (ty, left) in [
    for goal in ["(A : Type 0) → A → A", "(A : Type 0) → ℕ → ℕ"] {
    for goal in ["IsProp T30", "IsSet T30"] {
    for its in ["On q i", "q i"] {
    for list in [
    for n in 1..=30 {
    for shown in shown {
    for ty in [
    for ty in [
    for ty in [&wide, "(n : ℕ) × List ℕ × P n × (ℕ × ℕ × ℕ)", "R zero"] {
    for ty in [&wide, &deep, &row] {
    large : Small → S zero → Large → Large
    let (_, said, _) = told("Coded (ℕ × S zero × ℕ)", &format!("= hlevel {list}"));
    let (_, said, _) = told("IsProp (S zero)", "= hlevel S_up");
    let (_, said, _) = told_after(before, "Discrete T", proof);
    let (_, said, steps) = told_after(&before, "Coded (Wrap Bad)", "= hlevel many");
    let (_, said, steps) = told_after(&before, "M0 zero", &proof);
    let (_, said, steps) = told_after(&format!("{before}{anew}"), "Discrete T", "= hlevel anew");
    let (goal, hole) = ("At' {A = IsSet (List Ord)} hlevel", "= ?h");
    let (status, said, _) = told("Coded ℕ → Coded (ℕ × ℕ × ℕ)", proof);
    let (status, said, _) = told("IsSet (List ℕ) → IsSet ℕ", "h = hlevel grows");
    let (status, said, _) = told(goal, "by = hlevel (by, coded_pair, coded_nat)");
    let (status, said, _) = told(goal, "h l = hlevel (by_a_law, l)");
    let (status, said, _) = told_after(&axioms, &goal, "= hlevel P_prop");
    let (status, said, _) = told_after(&before, "Coded (Wrap Bad)", proof);
    let (status, said, _) = told_after(&before, "Coded Wide", "= hlevel codes");
    let (status, said, _) = told_after(&by_the_first, goal, "R h = hlevel");
    let (status, said, _) = told_after(&format!("{before}{once}"), "Discrete T", proof);
    let (status, said, _) = told_after(&format!("{before}{row}"), "IsSet T", proof);
    let (status, said, _) = told_after(&more, goal, "= λ _. decided");
    let (status, said, _) = told_after(more, goal, "= hlevel Fam_prop");
    let (status, said, _) = told_after(more, goal, "= λ _. found.is");
    let (status, said, steps) = told_after(before, &goal, "a y0 p q = hlevel op_P");
    let (status, said, steps) = told_after(before, &goal, "b0 = hlevel (At2_set, ℕ_set)");
    let (status, said, steps) = told_after(dear, &goal, "= hlevel P_prop");
    let all = "(coded_result, result_set, sum_set, coded_set, codes)";
    let along = "(to : A → B) (from : B → A) → ((x : A) → Path A (from (to x)) x) → Coded A";
    let anew = "axiom anew : ((x y : T) → Foo → Dec (Path T x y)) → Discrete T\n";
    let apart = |i: usize| format!("P (N {} {})", number(i), number(i / 20));
    let axioms: String = (0..400).map(|n| format!("axiom n{n} : ℕ\n")).collect();
    let before = "axiom g : ℕ → ℕ → ℕ
    let before = "axiom K : ℕ → Type 0
    let before = "axiom op : ℕ → ℕ → ℕ\naxiom op_P : (x y : ℕ) → P x → P y → P (op x y)\n";
    let before = "axiom Rot : ℕ → ℕ → ℕ → ℕ → Type 0
    let before = "axiom T : Type 0\naxiom Foo : Type 0\naxiom foo : Foo\naxiom X : Type 0 → Type 0 → Type 0
    let before = "F : ℕ → Type 0\nF n = Unit {0}\n\ng : ℕ → ℕ\ng n = n\n";
    let before = format!(
    let before = format!("{DATA}\ndata Wide : Type 0 where\n{wide}");
    let by_the_first = record(20, "  first : IsProp R\n", &|_| "R".into());
    let dear = "abbrev dbl : ℕ → ℕ\ndbl zero = zero\ndbl (suc n) = suc (suc (dbl n))\n\nabbrev Dear : ℕ → Type 0\nDear zero = P zero\nDear (suc n) = Dear n\n";
    let deep = (0..16).fold("S n".to_string(), |t, _| format!("(P n × {t})"));
    let deep = (0..30).fold("P n".to_string(), |t, _| format!("(P n × {t})"));
    let goal = "((A B : Type 0) (to : A → B) (from : B → A) → ((a : A) → Path A (from (to a)) a) → Coded B → Coded A) → Coded (ℕ × ℕ × ℕ)";
    let goal = "(h : (x : R zero) → Path (R zero) x x) → Law (R zero) (R zero) (λ x. x) (λ x. x) h → Coded (R zero)";
    let goal = "(R : Type 0) → IsProp (IsProp R) → IsProp (Wide R)";
    let goal = "IsProp (Fam zero)\nunfolding Fam found";
    let goal = "Path (Dec (Coded_by Four)) decided (dec_of found)";
    let goal = "Path Form found.is (fork tip (fork tip (fork tip tip)))";
    let goal = format!(
    let goal = format!("(a y0 : ℕ) → P a → P y0 → {lets}P y30");
    let goal = format!("(b0 : ℕ) → {lets}IsSet (At2 (At2 (At2 ℕ b0) b30) b30)");
    let goal = format!("IsProp ({in_a_row})");
    let in_a_row = (1..400).fold("P n0".into(), |rest, n| format!("P n{n} × ({rest})"));
    let lets: String = (0..30).map(twice).collect();
    let lets: String = (1..=30)
    let list = "(coded_by, coded_pair, coded_list, coded_nat, prop_coded, P_prop, Q_prop)";
    let list = "(grows, stays, again, coded_set, set_coded, prop_coded)";
    let list: Vec<String> = pairs().map(|(a, b)| format!("m{a}{b}")).collect();
    let long = "x".repeat(200);
    let more = "abbrev On : {A B : Type 0} → Path (Type 0) A B → 𝕀 → Type 0\nOn p i = p i\n";
    let more = "axiom J : Type 0 → Type 0 → Type 0\naxiom both3 : (A B C : Type 0) → Coded A → Coded B → Coded C → Coded (J (J A B) C)\n\
    let more = "axiom T : Type 0\naxiom L : Type 0 → Type 0\naxiom M : Type 0 → Type 0\naxiom T_set : IsSet T\n\
    let more = "data Form : Type 0 where\n  tip : Form\n  fork : Form → Form → Form\n\n\
    let more = "Fam : ℕ → Type 0\nFam zero = P zero\nFam (suc n) = P (suc n)\n\n\
    let more = "record OneAndMore (A : Type 0) : Type 0 where\n  one : A\n  other : List A\n";
    let more = format!(
    let more = format!(
    let more = format!(
    let more = more.replace("dropped", &format!("{long}2"));
    let more = more.replace("plain2", &format!("{long}1"));
    let mut before = "abbrev T0 : Type 0\nT0 = P zero\n".to_string();
    let mut before: String = (0..9)
    let named = |i: usize| match i % 2 {
    let nest = |first: &str| (0..16).fold(first.to_string(), |t, _| format!("({t} × A)"));
    let number = |i: usize| {
    let once =
    let pairs = || (0..9).flat_map(|a| (0..9).map(move |b| (a, b)));
    let proof = "= first_of (hlevel many, search known)";
    let proof = "= hlevel (again', hedberg, set_dec)";
    let proof = "= hlevel (hedberg, ra, rc, rd, rv, re, rf, foo)";
    let proof = "= hlevel (once, point)";
    let proof = "c = hlevel (coded_by, coded_pair, c)";
    let proof = format!("= hlevel ({})", list.join(", "));
    let record = |n: usize, first: &str, field: &dyn Fn(usize) -> String| {
    let row = "(k : ℕ) → ".repeat(30) + "P n";
    let row = "axiom Ru : (A : Type 0) → A → A → Type 0\naxiom Rg : (A : Type 0) → A → A → Type 0\naxiom Rw : (A : Type 0) → A → A → Type 0\naxiom Rv : (A : Type 0) → A → A → Type 0
    let row = format!("({}ℕ)", "P n → ".repeat(16));
    let said = antt_terms::with_large_stack(move |stack| {
    let shown = antt_terms::with_large_stack(move |stack| {
    let src = format!("{header}{PRE}\n{before}\nit : {goal}\nit {proof}\n");
    let steps = |n: usize| {
    let text = "data N : Type 0 where\n  z : N\n  s : N → N\n  t : N → N → N\n  u v w a b c d e f g h i j k l m n o p q r x y aa ab ac ad ae af ag ah ai aj ak al am an ao : N → N\n\nit : IsSet N\nit = hlevel\n";
    let text = move |goal: &str| format!("{PRE}{SETS}\nt : {goal}\nt {hole}\n");
    let twice = |n: usize| format!("let b{} : ℕ = g b{n} b{n} in ", n + 1);
    let wide = ["ℕ"; 12].join(" × ");
    let wide = vec!["P n"; 40].join(" × ");
    let wide: String = (0..200).map(|n| format!("  c{n} : ℕ → Wide\n")).collect();
    other : ℕ → List ℕ → ℕ → Large
    small : Small
    told_after("", goal, proof)
    told_under("", before, goal, proof)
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
    })
    });
    });
    });
    };
    };
    };
    };
  all : (k : ℕ) → P k → P n × P k × Q n p
  at : P n
  base : Circle
  both : A → B → ℕ
  code : A → ℕ
  cons : A → List A → List A
  data Empty : Type 0 where
  data Large : Type 0 where
  data Small : Type 0 where
  err : E → Result T E
  far : S (suc (suc n))
  fine : ℕ → Bad
  fun : ℕ → (ℕ → ℕ) → Bad
  hidden : {n : ℕ} → At' n → Mixed
  high : A → ℕ → High A
  inl : A → A ⊎ B
  inr : B → A ⊎ B
  is : Is n n
  law : ℕ
  limit : ℕ → (ℕ → ℕ → Ord) → Ord → Ord
  loop : (i : 𝕀) → Circle [ i = 0 ↦ base | i = 1 ↦ base ]
  low : High A
  mark : ℕ
  nil : List A
  none : Dep F
  none : Mixed
  ok : T → Result T E
  p : P n
  q : Q n p
  red green blue : Color
  rest : List (Result Color Void)
  several : List Color → Dep F
  some : (n : ℕ) → F n → P n → Dep F
  some : Mixed → (n : ℕ) → Mixed → S n → (S n → Mixed) → Mixed
  suc : ℕ → ℕ
  sup : (a : A) → (B a → Tree A B) → Tree A B
  top : Wrap Color
  up : F (F A) → Up' F A → Up' F A
  vnil : Vec zero
  wrap : A → Wrap A
  zero : ℕ
  zero' : Ord
"
"#;
"#;
"#;
#[expect(clippy::disallowed_methods, reason = "a test's look, after the check")]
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
-- a proposition, though its first part is none
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `hlevel L` proves `IsProp T` and `IsSet T` by the structure of `T` (spec §4.13), end to end.
/// A call that an `unfolding` line opens has computed: the refusal names the way round, and it serves.
/// A data type with no index and no path constructor is a set by its fields that do not recur.
/// A data type with no recursion, index or path is a retract of the sum of its constructors' fields.
/// A goal that has failed is not tried again under variables that can prove nothing, such as those that `Discrete T` binds; it is under a hypothesis that can.
/// A lemma that has lost its name would read as "nothing found".
/// A lemma that turns its goal's terms round serves as often as it takes, whatever stands beside the goal; and statements that imply one another are not tried in every order.
/// A listed lemma that carries a statement along a retract takes a record to its fields as nested pairs.
/// A part that fails is met again under each rule that fits a type around it.
/// A statement that is data keeps the row: the code of four fields nests to the right.
/// A term of data is a choice, which is not made for the author.
/// An argument that is a path, applied to a dimension, fits a term that is stuck so.
/// An entry that is stuck on the goal's own variable ends as the goal does. One that is a pair, or a universe, does not.
/// Each term names the one before it twice. The proof is bound once at each level, at a type that shares its parts too.
/// Equality of such a type is decided by its fields, if no recursive field is a function; and the decision computes.
/// Goals that convert get one verdict: a rule is fitted, and a premise is placed, by normal forms.
/// Lemmas whose premises grow have somewhere to go at each data type.
/// Listed terms of a record type close a lemma's premises. The lemma is not copied for each choice of them, unless a term shows what the goal does not.
/// The status of `it : goal`, proved by `proof`; its first error's message and its notes; and the steps of its elaboration.
/// The words of a call that broke off go by this number.
/// What a goal shows of such a proof, folded and unfolded, can be written where it is shown, under the `use` lines that it supposes.
/// What another part has proved is not at hand, so neither the order of the parts nor a neighbor turns the verdict.
/// What is proved once serves again, in the search and in the term.
/// Where a limit has stopped what is derived for the type, the call is told to rest on that, and not that nothing proves its goal.
/// Where what is left speaks of a type that is stuck on a definition, the refusal asks for that definition, and antt tries the line. Not for one that stands in a data type's argument.
abbrev Big : Type 0 → Type 0
abbrev El : ℕ → Type 0
abbrev found : Coded (Color × Wrap ℕ)
abbrev H : Type 0\nH = (u v : T) → Foo → Dec (Path T u v)
abbrev Keep : ℕ → ℕ → ℕ
abbrev Lent : ℕ → Type 0 → Type 0
abbrev Next : ℕ → Type 0
abbrev One : Type 0
axiom again : {A : Type 0} → (A → IsProp A) → IsProp A
axiom Ap : ℕ → ℕ → Type 0
axiom At2 : Type 0 → ℕ → Type 0
axiom At2_set : (A : Type 0) (n : ℕ) → IsSet A → IsSet (At2 A n)";
axiom back : (n : ℕ) → IsProp (G S n) → IsProp (S (suc (suc n)))
axiom beta : (F : ℕ → Type 0) (n : ℕ) → IsProp (F n) → IsProp (Ap (Lm F) n)
axiom both : (A : Type 0) → Discrete A → IsSet A → IsProp (X A A × A)\naxiom again' : Discrete T → IsSet T\n";
axiom both : (n : ℕ) → K0 n → K1 n → K n
axiom Both : (ℕ → ℕ) → (ℕ → ℕ) → Type 0
axiom both_alike : (b : ℕ → ℕ) → Both (λ x. b x) (λ y. b y)
axiom both_by : (A : Type 0) → Coded A → Coded₂ (ℕ × (ℕ × ℕ)) A
axiom brings : (n : ℕ) → ((IsProp (S (suc (suc n))) → IsProp (P n)) → IsProp (P n)) → IsProp (S (suc n))
axiom by_0 : (n : ℕ) → K0 n → K1 n
axiom by_1 : (n : ℕ) → K1 n → K0 n
axiom by_2 : (n : ℕ) → K2 n → K0 n
axiom by_a_law : (A B : Type 0) (to : A → B) (from : B → A) (back : (x : A) → Path A (from (to x)) x) → Law A B to from back → Coded A
axiom by_a_mark : (B : Type 0) → Mark B → (A : Type 0) → Coded B → Coded (List A)
axiom by_a_name : (A : Type 0) → Big A → Coded A
axiom by_a_path : (n : ℕ) → IsProp (Path ℕ (suc (suc n)) n) → At (suc n)
axiom by_a_record : (n : ℕ) → IsProp (Far (suc n)) → IsProp (S (suc (suc n)))
axiom by_both : (A B : Type 0) → Coded₂ B A → (to : A → B) (from : B → A) → ((x : A) → Path A (from (to x)) x) → Coded A
axiom by_k : (n : ℕ) → K n → K2 n";
axiom by_set : (x y : T) → IsSet T → Dec (Path T x y)\naxiom direct : (x y : T) → Foo → Dec (Path T x y)
axiom by_the_next : (n : ℕ) → IsProp (Next n) → IsProp (S n)
axiom by_twice : {{A : Type 0}} (B : Type 0) → Coded (B ⊎ B) → {along}
axiom by_wraps : {{A : Type 0}} (B : Type 0) → Coded (Wrap (Wrap B)) → {along}
axiom climbs {ℓ} : (A : Type 0) → St {ℓ + 1} A → St {ℓ} A
axiom coded_again : (A B : Type 0) → Coded A → Coded B → (to : A → B) (from : B → A) → ((x : A) → Path A (from (to x)) x) → Coded A
axiom coded_by : {A : Type 0} (B : Type 0) → Coded B → (to : A → B) (from : B → A) → ((x : A) → Path A (from (to x)) x) → Coded A
axiom coded_color : Coded Color
axiom coded_list : {A : Type 0} → Coded A → Coded (List A)
axiom coded_nat : Coded ℕ
axiom coded_pair : {A : Type 0} {B : A → Type 0} → Coded A → ((a : A) → Coded (B a)) → Coded ((a : A) × B a)
axiom coded_result : {A B : Type 0} → Coded A → Coded B → Coded (Result A B)
axiom coded_set : {A : Type 0} → Coded A → IsSet A
axiom coded_sum : {A B : Type 0} → Coded A → Coded B → Coded (A ⊎ B)
axiom coded_unit : Coded (Unit {0})
axiom facts_coded : {A B : Type 0} → IsProp A → IsProp B → Coded (A × B)
axiom Fr : Type 0 → Type 0
axiom G : (ℕ → Type 0) → ℕ → Type 0
axiom grows : {A : Type 0} → IsSet (List A) → IsSet A
axiom halves : (A : Type 0) → Two (List A) A → Coded₂ (List A) (List A)
axiom hedberg : {A : Type 0} → Discrete A → IsSet A\naxiom set_dec : {A : Type 0} → IsSet A → Discrete A
axiom K0 : ℕ → Type 0
axiom K1 : ℕ → Type 0
axiom K2 : ℕ → Type 0
axiom keeps : (n : ℕ) → At (Keep n (suc n)) → At n
axiom known : Coded (Wrap Bad)
axiom lends : (A : Type 0) → ((IsSet (List (List A)) → IsSet A) → IsSet A) → IsSet (List A)
axiom lends_by_cases : (n : ℕ) (A : Type 0) → (Lent n A → IsProp A) → IsProp (At2 A n)
axiom lent : (ℕ → IsProp T → IsProp T) → IsProp (X T (ℕ → IsProp T))\naxiom alone' : IsProp T → IsProp (X T (ℕ → IsProp T))
axiom List_set : {A : Type 0} → IsSet A → IsSet (List A)
axiom Lm : (ℕ → Type 0) → ℕ
axiom mints : (B : Type 1) → (B → IsProp (Up B)) → IsProp (Fr (Up B))
axiom Mk : Type 0 → Type 0
axiom mk_nat : Mk ℕ
axiom mk_pair : (A B : Type 0) → Mk A → Mk B → Mk (A × B)
axiom Of : ℕ → ℕ → ℕ → ℕ → Type 0
axiom of_prop : (x y z w : ℕ) → Rot x y z w → IsProp (Of x y z w)";
axiom One_prop : IsProp One
axiom P : ℕ → Type 0
axiom P_prop : (n : ℕ) → IsProp (P n)
axiom pair_prop : {A B : Type 0} → IsProp A → IsProp B → IsProp (A × B)
axiom plain : Discrete T → IsProp (X T H)\naxiom given : (H → ℕ → Discrete T) → IsProp (X T H)
axiom prop_coded : {A : Type 0} → IsProp A → Coded A
axiom Q : (n : ℕ) → P n → Type 0
axiom Q_prop : (n : ℕ) (p : P n) → IsProp (Q n p)
axiom ra : (x y : T) → Ru T x y → Rw T x y → Dec (Path T x y)\naxiom rc : (x y : T) → Rg T x y → Ru T x y\naxiom rd : (x y : T) → Rv T x y → Ru T x y
axiom renews : (A : Type 0) (n : ℕ) → ((k : ℕ) → At2 A k) → At2 A n
axiom result_set : {A B : Type 0} → IsSet A → IsSet B → IsSet (Result A B)
axiom rot : (x y z w : ℕ) → Rot y z w x → Rot x y z w
axiom rv : (x y : T) → Foo → Rv T x y\naxiom re : (x y : T) → Ru T x y → Rg T x y\naxiom rf : (x y : T) → Rg T x y → Rw T x y\n";
axiom S : ℕ → Type 0
axiom S_prop : (n : ℕ) → IsProp (P n × P zero) → IsProp (S n)
axiom S_two : IsProp (S (suc (suc zero)))
axiom S_up : (n : ℕ) → IsProp (S (suc n)) → IsProp (S n)
axiom set_coded : {A : Type 0} → IsSet A → Coded A
axiom St {ℓ} : Type 0 → Type 0
axiom stays : {A : Type 0} → IsSet A → IsSet A
axiom step : (n : ℕ) → ((k : ℕ) → IsProp (S k)) → IsProp (S n)
axiom sum_set {ℓ ℓ'} : {A : Type ℓ} {B : Type ℓ'} → IsSet A → IsSet B → IsSet (A ⊎ B)
axiom there : (F : ℕ → Type 0) (n : ℕ) → IsProp (F (suc (suc n))) → IsProp (G F n)
axiom to_a_path : (a b : ℕ) → At a → IsProp (Path ℕ a b)
axiom twice : {A B C : Type 0} → (A → B → IsProp C) → IsProp (A → B → C)
axiom twin : (A B : Type 0) → Coded₂ A A → Two A B
axiom two : Two ℕ ℕ
axiom Two : Type 0 → Type 0 → Type 0
axiom two_l : (A B : Type 0) → Two A B → Two (List A) B
axiom two_r : (A B : Type 0) → Two A B → Two A (List B)
axiom unwrapped : {{A : Type 0}} → Coded (Wrap A) → Coded A
axiom Up : Type 1 → Type 0
axiom W : (A : Type 0) → (A → Type 0) → Type 0
axiom W_set : (A : Type 0) (B : A → Type 0) → IsSet A → ((a : A) → IsSet (B a)) → IsSet (W A B)
axiom wrapped : {{A : Type 0}} → Coded (Wrap (Wrap A)) → Coded A
axiom ℕ_set : IsSet ℕ
Big A = Coded (List (List A))
const DATA: &str = r#"infixr 5 ◌⊎◌
const PRE: &str = r#"data ℕ : Type 0 where
const SETS: &str = r#"
data At' {A : Type 0} (a : A) : Type 0 where
data Bad : Type 0 where
data Circle : Type 0 where
data Color : Type 0 where
data Dep (F : ℕ → Type 0) : Type 0 where
data High {ℓ} (A : Type ℓ) : Type ℓ where
data Is (n : ℕ) : ℕ → Type 0 where
data List (A : Type 0) : Type 0 where
data Mixed : Type 0 where
data Ord : Type 0 where
data Result (T E : Type 0) : Type 0 where
data Tree {ℓ κ} (A : Type ℓ) (B : A → Type κ) : Type (ℓ ⊔ κ) where
data Up' (F : Type 0 → Type 0) (A : Type 0) : Type 0 where
data Vec : ℕ → Type 0 where
data Void : Type 0 where
data Wrap (A : Type 0) : Type 0 where
data ◌⊎◌ {ℓ ℓ'} (A : Type ℓ) (B : Type ℓ') : Type (ℓ ⊔ ℓ') where
El (suc n) = List (El n)
El zero = Ord
fn a_call_that_a_line_opens_shows_no_argument() {
fn a_code_keeps_the_shape_of_the_row() {
fn a_failure_holds_under_variables_that_prove_nothing() {
fn a_goal_of_data_is_refused() {
fn a_let_may_name_the_type() {
fn a_path_that_is_applied_is_shown() {
fn a_plain_data_type_is_a_set_by_its_fields() {
fn a_plain_data_type_is_a_sum() {
fn a_premise_on_other_terms_must_be_at_hand() {
fn a_proof_over_shared_terms_is_shared() {
fn a_refusal_does_not_double_with_each_level() {
fn a_refusal_names_what_is_left() {
fn a_set_by_its_fields_reads_back() {
fn a_shared_part_is_proved_once() {
fn a_statement_of_a_librarys_own_at_any_width() {
fn a_type_for_which_nothing_could_be_derived_is_named() {
fn a_type_that_does_not_unfold_is_asked_for() {
fn a_wide_record_is_seen_in_halves() {
fn an_entry_ends_as_the_goal_does_by_its_variable() {
fn equality_is_decided_by_the_fields() {
fn listed_facts_do_not_multiply() {
fn no_count_of_steps_refuses() {
fn no_width_and_no_depth_is_too_much() {
fn steps_across_have_no_count_and_no_order() {
fn the_fragment() {
fn the_prelude_has_each_lemma_that_a_tactic_names() {
fn the_try_by_cases_does_not_multiply() {
fn the_verdict_does_not_turn_on_how_the_goal_is_written() {
fn the_words_know_a_calls_ceiling() {
fn told(goal: &str, proof: &str) -> (Status, String, u64) {
fn told_after(before: &str, goal: &str, proof: &str) -> (Status, String, u64) {
fn told_under(header: &str, before: &str, goal: &str, proof: &str) -> (Status, String, u64) {
fn what_might_not_end_leads_no_further() {
found = hlevel (codes, coded_color)
Keep a b = a
Lent (suc n) A = IsProp (At2 (List A) (suc n)) → IsProp A
Lent zero A = IsProp (G S zero) → IsProp A
mutual
Next (suc n) = S (suc (suc n))
Next zero = S (suc zero)
One = (n : ℕ) × Path ℕ n zero
record At (n : ℕ) : Type 0 where
record Basket : Type 0 where
record Coded (A : Type 0) : Type 0 where
record Coded₂ (A B : Type 0) : Type 0 where
record Far (n : ℕ) : Type 0 where
record Law (A B : Type 0) (to : A → B) (from : B → A) (back : (x : A) → Path A (from (to x)) x) : Type 0 where
record Mark (A : Type 0) : Type 0 where
record R (n : ℕ) : Type 0 where
ruleset codes = (coded_unit, coded_nat, coded_list, coded_sum, coded_pair, coded_by, prop_coded, P_prop)
ruleset many = (by_wraps, by_twice, coded_by, coded_sum, coded_unit, coded_nat, wrapped, unwrapped)
Shut : Type 0
Shut = ℕ
use crate::session::{Status, check_file};
use super::supposed_lines::{glued_with_lines, lines_and_text, normal_with_lines};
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
