






















































































































































































































































































                    "abbrev L{i} : (A : Type 0) → A → A\nL{i} A a = L{p} A (L{p} A a)\n",
                    p = i - 1
                "abbrev D{k} : {ty} → ℕ → Type 0\nD{k} x a = D{next} x a × D{next} x (suc a)\n"
                "abbrev L0 : (A : Type 0) → A → A\nL0 A a = a\n".to_string()
                )
                assert!(told.is_empty() || *how == Some(BY_ARGUMENTS), "{name}");
                decl(c, "capped"),
                decl(c, "same-tree"),
                format!(
                hows(c, "byResult"),
                hows(c, "capped"),
                hows(c, "deeper"),
                hows(c, "mixed"),
                hows(c, "narrow"),
                hows(c, "same-tree"),
                hows(c, "wide"),
            "`{name}` took {} elaboration steps: was a shared node opened per arrival?",
            "a data type's parameter at the head",
            "a definition at the head",
            "a face that always holds",
            "a field on the diagonal",
            "a field's end, by the type of a field that is determined",
            "a head that the type binds",
            "a known head",
            "a recursive field's argument type",
            "a recursive field's index",
            "abbrev f : (h : Path {0} ℕ zero zero) {a : ℕ} (e : Q (h 0 + a)) → ℕ\nf h e = zero\n",
            "abbrev f : (L : Path1 (ℕ → Type 0) VN VN) {a : ℕ} → L 0 a → ℕ\nf L x = zero\n",
            "abbrev f : (R : ((i : 𝕀) → ℕ → Type 0) → Type 0) {L : Path1 (ℕ → Type 0) VN VN} (e : R (λ i. L i)) {a : ℕ} (x : L 0 a) → ℕ\nf R e x = zero\n",
            "abbrev f : (T : Type 0) (P : T → Type 0) {a : T} (e : P (lemma T a 0)) → ℕ\nf T P e = zero\n",
            "abbrev f : (x : (n : ℕ) → (i : 𝕀) → ℕ [ i = i ↦ zero ]) {a : ℕ} (e : (i : 𝕀) → Q (x a i)) → ℕ\nf x e = zero\n",
            "abbrev f : (x : (n : ℕ) → (i j : 𝕀) → ℕ [ i = j ↦ zero ]) {a : ℕ} (e : (i : 𝕀) → Q (x a i i)) → ℕ\nf x e = zero\n",
            "abbrev f : (x : (n : ℕ) → (i j : 𝕀) → ℕ [ i = j ↦ zero ]) {a : ℕ} (e : (i j : 𝕀) → [ i = j ] → Q (x a i j)) → ℕ\nf x e = zero\n",
            "abbrev f : {a : ℕ} (e : (k : (n : ℕ) → (i j : 𝕀) → ℕ [ i = j ↦ zero ]) (i : 𝕀) → Q (k a i i)) → ℕ\nf e = zero\n",
            "abbrev f : {a : ℕ} (e : (z : ℕ) (i : 𝕀) → Q (by_cases z a i)) → ℕ\nf e = zero\n",
            "abbrev f : {a : ℕ} (e : (z : ℕ) → Q (by_cases z a 0)) → ℕ\nf e = zero\n",
            "abbrev f : {X Y : Type 0} (L : Path1 (Type 0) (X × Y) Y) {a : L 0} (R : X → Type 0) (S : Y → Type 0) (e : R a.0) (g : S a.1) → ℕ\nf L R S e g = zero\n",
            "abbrev later : {C D : Cat} {X Y : C.Ob} → C.Hom X Y → Fun C D → ℕ\nlater h F = zero\n",
            "abbrev result : {C : Cat} {X : C.Ob} → C.Hom X X → Fun C C\nresult {C = C} h = record { obj = λ x. x ; map = λ f. f }\n",
            "abbrev same : {C D : Cat} {X Y : C.Ob} → Fun C D × C.Hom X Y → ℕ\nsame p = zero\n",
            "abbrev U{k} : Tr → Cat → Type 0\nU{k} t C = U{j} (nd t (lf zero)) (Op t C) × U{j} (nd (lf zero) t) C\n"
            "an end that is a record type",
            "an end that would unblock",
            "at an end",
            "C",
            "C",
            "data C (h : (n : ℕ) → Path {0} ℕ n n) : Type 0 where\n  c : {a : ℕ} (e : Q (D ℕ (λ i. h a i))) → C h\n",
            "data C (T : Type 0) : Type 1 where\n  c : (R : ((i : 𝕀) → T [ ]) → Type 0) (P : T → Type 0) {a : T} {h : Path {0} T a a} (e1 : R (λ i. h i)) (e2 : P (D T (λ i. h i))) → C T\n",
            "data C : Type 0 where\n  c : (x : (n : ℕ) → (i j : 𝕀) → ℕ [ i = j ↦ zero ]) {a : ℕ} (e : (i j : 𝕀) → Q (x a i i) [ ]) → C\n",
            "data C : ℕ → Type 0 where\n  c : (h : (n : ℕ) → Path {0} ℕ n n) {a : ℕ} → C (D ℕ (λ i. h a i))\n",
            "data C : ℕ → Type 0 where\n  c0 : (n : ℕ) → C n\n  c : (h : (n : ℕ) → Path {0} ℕ n n) {a : ℕ} (k : (u : Q (D ℕ (λ i. h a i))) → C zero) → C zero\n",
            "data C : ℕ → Type 0 where\n  c0 : (n : ℕ) → C n\n  c : (h : (n : ℕ) → Path {0} ℕ n n) {a : ℕ} (k : (u : ℕ) → C (D ℕ (λ i. h a i))) → C zero\n",
            "f",
            "f",
            "f",
            "later",
            "Make it explicit, `(A : …)`, and write it at each use",
            "on the diagonal",
            "past an eliminator, at a dimension of the type's",
            "past an eliminator, at an end",
            "result",
            "same",
            "the target's index",
            "under a hypothesis",
            "while deciding whether the implicit argument `{A}` of `one` is determined by its signature",
            "{n}: position {k} told by {told:?}"
            "{PRE}
            "{PRE}
            "{PRE}
            "{PRE}
            "{PRE}
            "{PRE}
            "{PRE}
            "{PRE}
            "{PRE}
            "{PRE}
            "{PRE}
            "{PRE}
            "{PRE}
            "{PRE}
            "{pre}
            "{pre}
            "{pre}
            "{pre}
            "{pre}\nabbrev Big : ℕ → Type 0\nBig zero = ℕ\nBig (suc n) = Big n × Big n\n\nabbrev twenty2 : ℕ\ntwenty2 = suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))))))))))))))\n\nabbrev bigWhole : {{p : Big twenty2}} → Path (Big twenty2) p p → ℕ\nbigWhole q = zero\n\nabbrev bigLeft : {{p : Big twenty2}} → IsZero p.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0 → ℕ\nbigLeft z = zero\n"
            "{pre}\nabbrev both : {{p : ℕ × ℕ}} → IsZero p.0 → IsZero p.1 → ℕ\nboth z w = zero\n\nabbrev «use» : ℕ\n«use» = both isZero isZero\n"
            "{pre}\nabbrev f : (L : Path1 (ℕ → Type 0) K VN) {{n : ℕ}} → ((i : 𝕀) → L i n) → ℕ\nf L x = zero\n"
            "{PRE}\nabbrev f : {{n : ℕ}} (v : Vec ℕ n) {{m : ℕ}} → Vec ℕ (n + m) → ℕ\nf v w = zero\n"
            "{pre}\nabbrev fr : {{p : ℕ → ℕ × ℕ}} → ((y : ℕ) → IsZero (p y).0) → ((y : ℕ) → IsZero (p y).1) → ℕ\nfr a b = zero\n\nabbrev «use» : ℕ\n«use» = fr (λ y. isZero) (λ y. isZero)\n"
            "{pre}\nabbrev fr1 : {{p : ℕ → ℕ × ℕ}} → ((y : ℕ) → IsZero (p y).0) → ℕ\nfr1 a = zero\n"
            "{pre}\nabbrev fr2 : {{p : ℕ → ℕ × ℕ}} → IsZero (p zero).0 → IsZero (p zero).1 → ℕ\nfr2 a b = zero\n"
            "{pre}\nabbrev g : (L : Path1 (ℕ → Type 0) K VN) (i : 𝕀) {{n : ℕ}} → L i n → ℕ\ng L i x = zero\n"
            "{PRE}\nabbrev h : {{n : ℕ}} (v : Vec ℕ n) {{F : ℕ → Type 0}} → F n → ℕ\nh v x = zero\n"
            "{PRE}\nabbrev line : {{a : ℕ}} → ((i : 𝕀) → ℕ [ i = 0 ↦ a ]) → ℕ\nline l = l 1\n"
            "{pre}\nabbrev nest : {{p : (ℕ × ℕ) × ℕ}} → IsZero p.0.0 → IsZero p.0.1 → IsZero p.1 → ℕ\nnest a b c = zero\n\nabbrev usen : ℕ\nusen = nest isZero isZero isZero\n"
            "{pre}\nabbrev nest2 : {{p : (ℕ × ℕ) × ℕ}} → IsZero p.0.0 → IsZero p.1 → ℕ\nnest2 a c = zero\n"
            "{PRE}\nabbrev ph : (P : ℕ → Type 0) {{a : ℕ}} → P a → ℕ\nph P x = zero\n\nabbrev subst : {{A : Type 0}} (P : A → Type 0) {{a b : A}} → Path A a b → P a → P b\nsubst P p x = coe 0 1 (i. P (p i)) x\n\nabbrev join : (M : Type 0 → Type 0) {{A : Type 0}} → M (M A) → ((X : Type 0) → M (M X) → M X) → M A\njoin M {{A}} m j = j A m\n\nabbrev u : Vec (Vec ℕ zero) zero → Vec ℕ zero\nu v = join (λ X. Vec X zero) v (λ X w. nil)\n"
            "{pre}\nabbrev take : {{A : Type 0}} (m : ℕ) {{n : ℕ}} → Vec A (m + n) → ℕ\ntake m xs = m\n"
            "{pre}\nabbrev takeE : {{A : Type 0}} (m n : ℕ) → Vec A (m + n) → ℕ\ntakeE m n xs = m\n\nabbrev u : Vec ℕ (suc (suc zero)) → ℕ\nu v = takeE (suc zero) (suc zero) v\n"
            "{pre}\nabbrev twins : {{p q : ℕ × ℕ}} → IsZero p.0 → IsZero q.0 → ℕ\ntwins a b = zero\n"
            "{pre}\nabbrev two : {{A : Type 0}} {{p q : ℕ × ℕ}} → IsZero p.0 → IsZero q.0 → ℕ\ntwo a b = zero\n"
            "{pre}\nG : ℕ → Type 0\nG n = ℕ\n\nabbrev known : {{f : ℕ → ℕ}} {{c : ℕ}} → G c → IsZero (f c) → ℕ\nknown a b = zero\n"
            "{pre}\nrecord R : Type 0 where\n  fst : ℕ\n  snd : ℕ\n\nabbrev nom : {{r : R}} → IsZero r.fst → IsZero r.snd → ℕ\nnom a b = zero\n\nabbrev usenom : ℕ\nusenom = nom isZero isZero\n"
            "{PRE}{CATS}
            "{PRE}{pre}
            "{said}"
            "{said}"
            "{X} {Y}",
            "{X} {Y}",
            "{X}",
            "{}: {:?}, {:?}",
            "{}abbrev f : {{a b : ℕ}} → {binder} → P a → D1 x a → Q b\nf {{a}} {{b}} x y t = q b\n",
            (
            (
            ("a-pattern", &[&[1], &[]]),
            ("an-end", &[&[2], &[], &[]]),
            ("bare", &[&[1, 2], &[], &[]]),
            ("Boxed", &[&[1], &[]]),
            ("by-its-fields", &[&[], &[], &[]]),
            ("by-the-result", &[&[], &[]]),
            ("by_cases", &[&[2], &[], &[]]),
            ("checked", "{C} of `map'`"),
            ("checked", "{X} of `map'`"),
            ("checked", "{Y} of `map'`"),
            ("collapsing-alias", &[&[2], &[], &[]]),
            ("concrete", "{X} of `map'`"),
            ("forgets", "{a} of `a-family`"),
            ("Holds.field-with-an-implicit", &[&[], &[2], &[]]),
            ("in-a-block", &[&[1], &[], &[3], &[]]),
            ("in-a-collapsing-block", &[&[2], &[], &[]]),
            ("inner-head", &[&[], &[]]),
            ("on-even", &[&[2], &[], &[]]),
            ("on-odd", &[&[1], &[], &[]]),
            ("projected", &[&[2], &[], &[]]),
            ("sealed-head", &[&[2], &[], &[]]),
            ("split-alike", &[&[3], &[], &[], &[]]),
            ("split-apart", &[&[4], &[], &[], &[], &[]]),
            ("supplied-head", &[&[], &[], &[]]),
            ("supplied-then-exact", &[&[], &[3], &[], &[]]),
            ("through-an-alias", &[&[3], &[3], &[3], &[]]),
            ("two-implicits", &[&[3], &[4], &[], &[], &[]]),
            ("under-a-constant-λ", &[&[2], &[], &[]]),
            ("under-formers", &[&[3], &[3], &[], &[]]),
            (hows(c, "dearThenCheap"), hows(c, "dearThenCheap2")),
            (hows(c, "ends"), told_by(c, "ends")),
            (hows(c, "id"), hows(c, "hd"), hows(c, "compose")),
            (hows(c, "rfl"), hows(c, "sym")),
            (hows(c, "top"), hows(c, "inside"), hows(c, "written")),
            (left_open(c, "f"), decl(c, "f").steps.elaboration)
            )
            ));
            ),
            .as_deref()
            .contains("lands at index `1`"),
            .finding()
            .is_some_and(|h| h.contains("determined only by the result type of `rfl`")),
            .message
            // (said only of what is determined by arguments)
            // (the argument that determines the head can only be checked: head and implicit are both left)
            // `Ap (λ _. ℕ) a` computes to `ℕ`
            // `K A` is `ℕ`: no occurrence there; `List A` tells
            // `P := λ _. ℕ` forgets `a`
            // `P a : ⊤`: conversion at a type with one element reads neither side
            // a `[φ]` splits the rest of the telescope into two paths, which agree
            // a definition that does not unfold here may drop its argument where it does
            // a path's end under a function by cases
            // a type former's parameter, and a field's own implicit argument behind the record
            // an alias counts through its body: a path type's family and its two ends
            // applied to a variable that the type binds: a Miller pattern, whole
            // determined, but by two positions together
            // on the path `i = 0` the hypothesis of `x` holds and `x` tells; on the path `i = 1` it never does; `y` tells on both
            // positions count the block's parameters first, as the row's telescope does
            // the block's `x : KN n` is `ℕ`: the member's own argument tells the block's parameter
            // the implicit itself is the type: told by each argument that has it
            // the members of a `mutual` block
            // under a data type and a constructor
            3 * signature(d) < signature(&paid),
            [decl(c, "top"), decl(c, "inside"), decl(c, "written")],
            assert!(d.obligations.iter().any(told), "{d:?}");
            assert!(d.steps.elaboration < 100_000, "{name}: {:?}", d.steps);
            assert!(said.contains(it), "{said}");
            assert_eq!(d.status, Status::Admitted, "{d:?}");
            assert_eq!(d.status, Status::Admitted, "{d:?}");
            assert_eq!(d.status, Status::Admitted, "{d:?}");
            assert_eq!(d.status, Status::Unsolved, "{d:?}");
            assert_eq!(decl(c, name).status, Status::Admitted, "{name}");
            assert_eq!(got, told, "{name}");
            bad.errors[0].actual().as_deref(),
            bad.errors[0].expected().as_deref(),
            d.name,
            d.steps,
            d.steps.elaboration
            d.steps.elaboration < bound,
            decl(c, "bug"),
            decl(c, "bug2"),
            decl(c, "byResult"),
            decl(c, "compose"),
            decl(c, "dearThenCheap"),
            decl(c, "dearThenCheap2"),
            decl(c, "deep"),
            decl(c, "deeper"),
            decl(c, "hd"),
            decl(c, "id"),
            decl(c, "late"),
            decl(c, "mixed"),
            decl(c, "narrow"),
            decl(c, "paid"),
            decl(c, "q4"),
            decl(c, "q5"),
            decl(c, "rfl"),
            decl(c, "shallow"),
            decl(c, "sigA"),
            decl(c, "sigA2"),
            decl(c, "sigC"),
            decl(c, "sq"),
            decl(c, "sym"),
            decl(c, "told"),
            decl(c, "use"),
            decl(c, "use"),
            decl(c, "wide"),
            for (how, told) in hows(c, name).iter().zip(&got) {
            hows(c, "deep"),
            hows(c, "ends3"),
            hows(c, "late"),
            hows(c, "shallow"),
            hows(c, "sigA"),
            hows(c, "sq"),
            if i == 0 {
            let d = decl(c, name);
            let d = decl(c, name);
            let got = told_by(c, name);
            let how = &rows.find(|g| g.name == name).expect("a row").determined;
            let mut rows = c.table.rows().map(|(_, g)| g);
            let next = k + 1;
            let told = |u: &crate::report::Obligation| u.origin.describe.contains(left);
            None
            paid.steps
            said.contains("arguments `{A}` and `{B}` of `two` are determined"),
            said.starts_with("in its elaboration") && said.contains("stopped at the step limit"),
            Some(BY_ARGUMENTS),
            Some(BY_ARGUMENTS),
            Some(BY_ARGUMENTS),
            told.iter().all(explicit),
            tower(ty)
            tower.push_str(&format!(
            Vec::from_iter((how.iter()).map(|it| crate::elab::determined::told_by(*it).bits()))
            }
            }
            } else {
        "[needs a calm machine] took {:?}",
        "[needs a calm machine] took {:?}",
        "beside",
        "Big {} / big {} elaboration steps: the closed application was unfolded",
        "bigWhole {} / bigLeft {} elaboration steps: the field tree was walked",
        "Bool-ind",
        "both",
        "by-fields",
        "cap",
        "cong",
        "dearThenCheap {}",
        "dearThenCheap2 {}",
        "e",
        "f",
        "f",
        "f",
        "fr",
        "fr1",
        "fr2",
        "fun",
        "g",
        "g",
        "g",
        "h",
        "half",
        "half",
        "half2",
        "known",
        "nest2",
        "never",
        "phantom",
        "pub {PRE}
        "pub {PRE}
        "stating `capped` took {} elaboration steps: was the partial element walked before the type?",
        "stating `same-tree` took {} elaboration steps: was an endpoint's tree walked before the family?",
        "t1",
        "take",
        "the tower over the settled `A` was opened: {} elaboration steps",
        "twins",
        "two",
        "two",
        "uncong",
        "unit",
        "useBeside",
        "useFun",
        "useTwo",
        "useUnit",
        "useWrap",
        "wrap",
        "{:?}",
        "{a:?}"
        "{A} {p} {q}",
        "{A}",
        "{A}",
        "{a}",
        "{a}",
        "{bad:?}"
        "{f} {c}",
        "{F}",
        "{f}",
        "{f}",
        "{k}",
        "{m}",
        "{n} {m}",
        "{n}",
        "{n}",
        "{n}",
        "{n}",
        "{n}",
        "{n}",
        "{n}",
        "{n}",
        "{PRE}
        "{PRE}
        "{PRE}
        "{PRE}
        "{PRE}
        "{PRE}
        "{PRE}
        "{PRE}
        "{PRE}
        "{PRE}
        "{PRE}
        "{PRE}
        "{PRE}
        "{PRE}
        "{PRE}
        "{PRE}
        "{PRE}
        "{PRE}
        "{PRE}
        "{PRE}
        "{PRE}\nabbrev pr : {{A B : Type 0}} → A → B → A × B\npr x y = (x, y)\n
        "{PRE}data S¹ : Type 0 where
        "{PRE}{CATS}
        "{PRE}{CATS}
        "{PRE}{CATS}
        "{PRE}{CATS}
        "{PRE}{tower}abbrev sig : {{A : Type 0}} {{k : ℕ}} (a : A) → Vec A (k + zero) → Path A (L12 A a) (L12 A a)\nsig a v = λ i. L12 _ a\n"
        "{p} {q}",
        "{P}",
        "{p}",
        "{p}",
        "{p}",
        "{p}",
        "{p}",
        "{p}",
        &format!(
        &format!(
        &format!(
        &format!(
        &format!(
        &format!(
        &format!(
        &format!(
        &format!(
        &format!(
        &format!(
        &format!(
        &format!(
        &format!(
        &format!(
        &format!(
        &format!(
        &format!(
        &format!(
        &format!(
        &format!(
        &format!(
        &format!(
        &format!(
        &format!(
        &format!(
        &format!(
        &format!(
        &format!(
        &format!(
        &format!(
        &format!(
        &format!(
        &format!(
        &format!(
        &format!(
        &format!(
        &format!(
        &format!("{pre}\nabbrev both : {{n : ℕ}} (b : Bool) → T b n → ℕ\nboth b t = zero\n"),
        &format!("{PRE}\nabbrev cap : {{a : ℕ}} (i : 𝕀) → ℕ [ i = 0 ↦ a ] → ℕ\ncap i x = x\n"),
        &format!("{PRE}\nabbrev f : {{n : ℕ}} → Vec ℕ (n + zero) → ℕ\nf xs = zero\n"),
        &format!("{pre}\nabbrev g : (P : ℕ → ℕ) {{a : ℕ}} → Vec ℕ (dbl (P a)) → ℕ\ng P v = zero\n"),
        &format!("{PRE}\nabbrev g : {{n : ℕ}} → Vec ℕ (zero + n) → ℕ\ng xs = zero\n"),
        &format!("{pre}\nabbrev half : {{p : ℕ × ℕ}} → IsZero p.0 → ℕ\nhalf z = zero\n"),
        &format!("{PRE}\nabbrev phantom : {{A : Type 0}} → ℕ → ℕ\nphantom n = n\n"),
        &format!("{pre}\nabbrev whole : {{p : ℕ × ℕ}} → Path (ℕ × ℕ) p p → ℕ\nwhole q = zero\n"),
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
        ("a function", over("(ℕ → ℕ)", "(x : ℕ → G b)")),
        ("a pair", over("(ℕ × ℕ)", "(x : ℕ × G b)")),
        ("a path", over("Path {0} ℕ zero zero", "(x : Path {0} ℕ (K b) (K b))")),
        ("a record", over("Rc zero", "(x : Rc (K b))")),
        ("C", format!("abbrev dbl : ℕ → ℕ
        ("dagwalk", vec![a, a, None, None], 2_000),
        ("G", over("ℕ", "(x : G b)")),
        ("G'", format!("{}abbrev f : {{a b : ℕ}} {{x : G b}} (v : Wn x) → P a → D1 x a → Q b\nf {{a}} {{b}} {{x}} v y t = q b\n", tower("ℕ"))),
        ("L", format!("{}abbrev f : {{a b : ℕ}} → (i : 𝕀) → P a → D1 (loop i) a → Q b\nf {{a}} {{b}} i x t = q b\n", tower("S¹"))),
        ("nested", vec![a, None, None], 12_000),
        ("R", format!("abbrev Tree : ℕ → (i : 𝕀) → R (loop i) → ℕ → Type 0
        ("shared", vec![a, a, None], 2_000),
        ("slow", vec![r, r], 2_000),
        ("T1", "abbrev f : {a b : ℕ} → (A : Path {1} (Type 0) ℕ ℕ) → (i : 𝕀) → (y : A i) → P a → D y a → Q b\nf {a} {b} A i y t u = q b\n".into()),
        ("T2", "abbrev T : ℕ → Type 0
        ("T4", "abbrev f : {a b : ℕ} → P a → ((A : Path {1} (Type 0) ℕ ℕ) (i : 𝕀) (y : A i) → D y a) → Q b\nf {a} {b} t u = q b\n".into()),
        ("twice", vec![a, None, a, None], 2_000),
        ("Z3", "abbrev D3 : ℕ → (T : Type 0) → ((i : 𝕀) → T) → T
        ("Z9", "abbrev D4 : ℕ → (T : Type 0) → (i : 𝕀) → ((k : 𝕀) → T) → T
        (decl(c, "c4"), decl(c, "c5"), decl(c, "d4"), hows(c, "d4"))
        (decl(c, "v1"), decl(c, "mk"), decl(c, "eta"), decl(c, "bad"))
        (Some("Vec ℕ 0"), None)
        )
        )
        )
        )
        )
        )
        )
        )
        ));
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
        ),
        ),
        ),
        );
        );
        );
        );
        );
        );
        .clone()
        .collect();
        .collect();
        .filter(|g| g.name == n)
        .filter_map(|(x, how)| x.as_ref().filter(|x| !x.instance && how.is_none()));
        .find(|d| d.name == n)
        .find(|g| g.name == n)
        .find(|u| u.origin.describe.contains("{a} of `rfl`"))
        .iter()
        .iter()
        .last())
        .map(|(_, g)| g)
        .map(|(_, g)| g)
        .map(|i| format!("let p{} = pr p{i} p{i} in ", i + 1))
        .map(|i| {
        .obligations
        .rows()
        .rows()
        .table
        .table
        .unwrap_or_else(|| panic!("no declaration {n}: {:?}", c.decls))
        .unwrap_or_else(|| panic!("no global {n}"));
        .unwrap_or_else(|| panic!("{l:?}"));
        // (`C` waits before the folded application and after it: the later wait is the one that counts)
        // (`x` is known where the result type is read: the path before it determines it. A use may have any
        // (a backstop only — the step bound above is the machine-independent guard; a bound of
        // (a backstop only — the step bound above is the machine-independent guard; a bound of
        // (the elaborator's look-ahead reads that class: with `X` by arguments the λ would meet an undetermined type)
        // (what stands in a known head's spine is not told EXACTLY, as in an explicit binder's: a use's `C` can
        // `x` determines `X` exactly: the find under `P` does not end the search before it
        // `X` stands under `P`, which `w` makes known, and bare in the result type: by the result, as before the decision
        // A constructor's row has its fields and then its type's parameters, which stand before the fields.
        // and so it stays where another implicit of the signature needs the clause
        // forget it)
        // seconds flaked under load)
        // seconds flaked under load)
        // term there, so `f x` is still no pattern)
        // the older rule's first pass decides (`X` by the result), and the tower is never opened
        ]
        ] {
        ] {
        ];
        a.note
        a.steps.elaboration
        a.steps.elaboration < 40_000,
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(!said.contains("determined by its signature"), "{said}");
        assert!(bits("boxed").is_empty());
        assert!(c.decls.iter().all(|d| d.status == Status::Admitted));
        assert!(d.obligations.is_empty() && d.errors.is_empty(), "{d:?}");
        assert!(open.contains("{a}"), "{name}: {open}");
        assert!(open.contains("{a}"), "{name}: {open}");
        assert!(steps < 10_000, "{name}: {steps} elaboration steps");
        assert!(steps < 2_000, "{steps}");
        assert!(steps < 5_000, "{name}: {steps} elaboration steps");
        assert_eq!(*h, want, "{name}");
        assert_eq!(bits("again"), [0, 0, 0b110, 0b10]);
        assert_eq!(bits("at"), [0b10, 0, 0, 0b1000]);
        assert_eq!(bits("cons"), [0b10, 0, 0, 0b110]);
        assert_eq!(d.status, Status::Admitted, "{d:?}");
        assert_eq!(d.status, Status::Admitted, "{d:?}");
        assert_eq!(d.status, Status::Admitted, "{d:?}");
        assert_eq!(d.status, Status::Admitted, "{d:?}");
        assert_eq!(d.status, Status::Admitted, "{d:?}");
        assert_eq!(d.status, Status::Admitted, "{name}: {d:?}");
        assert_eq!(d.status, Status::Admitted, "{name}: {d:?}");
        assert_eq!(d.status, Status::Admitted, "{name}: {d:?}");
        assert_eq!(decl(&c, "advised").status, Status::Admitted);
        assert_eq!(decl(c, "deep").status, Status::Admitted);
        assert_eq!(decl(c, "looks-ahead").status, Status::Admitted);
        assert_eq!(decl(c, "waits-twice").status, Status::Admitted);
        assert_eq!(f.status, Status::Admitted, "{name}: {f:?}");
        assert_eq!(hows(c, "a-family"), [a, a, None, a, None]);
        assert_eq!(hows(c, "beside-a-new-one"), [a, None, r, None, a, None]);
        assert_eq!(hows(c, "by-the-result"), [a, None, r, None]);
        assert_eq!(hows(c, "cheap"), [a, None, r, None, None]);
        assert_eq!(hows(c, "deep"), [a, None, a, None, None]);
        assert_eq!(hows(c, "in-a-block"), [a, a, None, a, a, None]);
        assert_eq!(hows(c, "in-the-result"), [a, None, Some(How::ByResult)]);
        assert_eq!(hows(c, "Loop"), [a, None, a, None]);
        assert_eq!(hows(c, "map'"), [a, a, None, a, a, None]);
        assert_eq!(hows(c, "waits-twice"), [a, r, None, None, a, None, None]);
        assert_eq!(told_by(c, "exactly"), told);
        assert_eq!(told_by(c, "map'"), told);
        b.steps.elaboration
        b.steps.elaboration
        b.steps.elaboration < 70_000,
        bad.errors[0]
        big.0.steps.elaboration < 2_000 && big.1.steps.elaboration < 2_000,
        big.0.steps.elaboration,
        big.1.steps.elaboration
        capped.steps.elaboration
        capped.steps.elaboration < 5_000,
        d.steps.elaboration
        d.steps.elaboration < 2_000,
        d.steps.elaboration < 5_000 && b.steps.elaboration < 5_000,
        d.steps.elaboration,
        for (name, left) in [
        for (name, told) in rows {
        for d in &c.decls {
        for d in &c.decls {
        for it in [
        for k in (1..depth).rev() {
        for name in ["a-family", "named", "map'", "synthesized"] {
        for name in ["R", "D"] {
        format!(
        How::ByArguments(_) => BY_ARGUMENTS,
        How::ByResult => how,
        hs.1,
        hs.4,
        let (a, r) = (Some(BY_ARGUMENTS), Some(How::ByResult));
        let (open, steps) = with(&format!("{pre}{text}"), |c| {
        let a = Some(BY_ARGUMENTS);
        let a = Some(BY_ARGUMENTS);
        let bits = |name: &str| {
        let c = crate::session::check_file_with(&src, crate::session::CheckOptions::under(limits));
        let d = with(&format!("{pre}{text}"), move |c| decl(c, of));
        let d = with(&format!("{pre}{text}"), |c| decl(c, "C"));
        let depth = 34;
        let explicit = |j: &usize| row.telescope.get(*j).is_some_and(Option::is_none);
        let f = with(&format!("{pre}{text}"), |c| decl(c, "f"));
        let j = k - 1;
        let limits = antt_terms::store::Limits::on(stack).with_max_steps(100_000);
        let mut tower = format!("abbrev D{depth} : {ty} → ℕ → Type 0\nD{depth} x a = ℕ\n");
        let open = with(&format!("{pre}{text}"), |c| left_open(c, "f"));
        let r = Some(How::ByResult);
        let rows: [(&str, &[&[usize]]); 24] = [
        let said = decl(&c, "later").errors[0].message.finding();
        let said = decl(&c, "one").errors[0].message.finding();
        let said = decl(&c, "two").errors[0].message.finding();
        let split = format!(
        let steps = decl(c, "cheap").steps.elaboration;
        let steps = f.steps.elaboration;
        let told = crate::elab::determined::told_by(*how);
        let told: [&[usize]; 5] = [&[1], &[], &[4], &[], &[]];
        let told: [&[usize]; 6] = [&[2], &[2], &[], &[], &[], &[]];
        matches!(&q4.notes[..], [(_, n)] if n.contains("can never hold here (it reads `i = 0 ∧ i = 1`), so it is not checked or used")),
        move |c| names.map(|n| decl(c, n)),
        q4.notes
        started.elapsed()
        started.elapsed()
        started.elapsed() < std::time::Duration::from_secs(60),
        started.elapsed() < std::time::Duration::from_secs(60),
        tower
        tower.push_str(&format!(
        tree.steps.elaboration
        tree.steps.elaboration < 10_000,
        undetermined(&format!("{PRE}{CATS}\n{text}"), name, told);
        undetermined(&split, "split", "{X}");
        vec![
        vec![Some(BY_ARGUMENTS), Some(How::ByResult), None, None, None]
        Vec::from_iter((1..=64).filter(|it| told.is_by(*it)).map(|it| k + it))
        |c| (decl(c, "bigWhole"), decl(c, "bigLeft")),
        |c| (decl(c, "both"), decl(c, "use")),
        |c| (decl(c, "fr"), decl(c, "use")),
        |c| (decl(c, "funext"), hows(c, "funext")),
        |c| (decl(c, "g"), decl(c, "useG")),
        |c| (decl(c, "g"), hows(c, "g")),
        |c| (decl(c, "nest"), decl(c, "usen")),
        |c| (decl(c, "nom"), decl(c, "usenom")),
        |c| (decl(c, "ph"), decl(c, "subst"), decl(c, "u")),
        |c| (decl(c, "split"), hows(c, "split")),
        |c| ["slow", "shared", "dagwalk", "twice", "nested"].map(|n| (n, decl(c, n), hows(c, n))),
        |c| decl(c, "f"),
        |c| decl(c, "g"),
        |c| decl(c, "line"),
        |c| decl(c, "u"),
        |c| decl(c, "whole"),
        |c| {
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
        },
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
    .expect("a global");
    // (a constructor's fields are examined in an environment of their own)
    // (an argument's type that unfolds to 2¹² different leaves, with `Fun C C` in the last)
    // (as built: one of record type that earlier arguments determine only field by field is not known; it is itself accepted)
    // (guards against an underflow of the level arithmetic)
    // (measured: 636, 672, 437, 498 — and 9,010 for `nested`, three arrivals a level plus
    // (no end is released, and the declared type of `h` determines `a`)
    // (the control: `M` stands only under `pick`, so this signature pays for the head)
    // (the type the message calls expected is given as data too, alone: the report's `expected`)
    // (two implicits of one name: only the result type determines the block's, so it is not known where the argument's type is read)
    // (what one branch of a `[φ]` determines is not known in the next. On the path `i = here` the hypothesis of `h` never holds, `F`
    // (whatever position is recorded is a later, explicit position of this telescope)
    // (without the dimension in the read-back context this panicked)
    // `A` by arguments (`Boxed A`), `r` by the result only (`r A.pt A.pt` in an argument is
    // `A` by ARGUMENTS — the guard that the read-back and its index do find a mention
    // `a` by the result
    // `A`); the kept application, read back, mentions `A`, so pass 1 may not decide and pass 2 finds
    // `D1 : ty → ℕ → Type 0`, 34 definitions deep, each twice the next
    // `deeper`: pass 1 opens the outer `Wrap`, keeps `Wrap A` and finds `A` by the result (the type
    // `rfl` stands where `sym`'s argument is CHECKED against `Path ?A ?a ?b` once those are
    // `T` implicit (by arguments, from `Q`'s type) so that `Wr (…)` is
    // `t`, so that application reaches `T`, `t`, `q` and not `a` — pass 1 decides
    // `W`) was kept — `A` itself by arguments from `x`, so pass 1 settles with `n` by the result
    // a field met under a FURTHER projection: the field's metavariable is split in turn, so every
    // a hypothesis dead in one branch of an enclosing one
    // a nominal record's fields count the same way
    // a plain Π in the unfolded result still determines through its domain (result-class)
    // a result-determined implicit bound AFTER the binder whose folded application (`G A`, under
    // a thousand nested applications of the alias `F`, for `nested`
    // and the kept application is read: `n` is not in its scope, so not tested against it
    // as a result position, so no argument scan exists to upgrade `A` — pass 1 opens `D11` one
    // before; projected at its unit component only, the missing one is named
    // binder order no longer decides the cost: both a few dozen steps (the unbounded walk alone
    // decides — before the declined application was read for WHICH implicits it mentions, the
    // deep, leaves the rest folded (a cut, not in an argument), finds `A` under `Boxed`, decides
    // determined by the RESULT alone: `Ent` unfolds to a Π whose domain `D11 A.car` is walked
    // gives `C`, and `h2` is read after it. On the path `i = there` `h` is read first, before `F`, and `h2` never holds. Both ways
    // implicit occurs whole
    // known from the expected type: everything is solved
    // leaf reached is enough — and one leaf short is named
    // machine-independent: unfolding `exp2 sixteen` would cost tens of thousands of steps (a
    // machine-independent: walking the 2²² leaves would cost steps in the millions; as built
    // mentions `A` alone, so what pass 1 leaves folded of it cannot hold `r`, and pass 1
    // multiset membership: 13.7 M steps a signature)
    // no pattern — `A.pt` is not a variable the type binds); the dear argument `D11 A.car`
    // numeral of 65,536); as built the two take a few dozen (22 and 35)
    // one leaf of 2^22 reached: read in no time
    // one stopped scan (≈25 k) and a settlement; two for the second — against 115 k for the old
    // opened for it and `D T (λ i. q i)` beneath is KEPT; the path is an explicit binder `q` over
    // passes ran on to the unbounded one for it (a math library's `{r}` sections over
    // record type that is a large SHARED value (2^22 leaves as a tree) costs nothing when the
    // round, since the branch that is walked first is the one whose finds could be left behind)
    // spends 30.7 k on `wide`'s `D11 A.car`)
    // stands it mentions `A` and `i`, not `n`, so pass 1 decides
    // text under a hypothesis dead where it stands is not elaborated, so an implicit that is named
    // the argument type's own elaboration; quadratic probing made that 5·10⁵)
    // the explicit spelling is the way out, and its uses solve nothing they should not
    // the fields are looked into only once a projection is met, and only where one leads: a
    // the non-unit component is still required: mentioned nowhere, the implicit is refused as
    // the one shape where the panic hid an ADMISSION: an explicit head applied past the dead λ*
    // the read-back crossing an extension type's dimension binder: `Sq A a a` takes pass 1's one
    // the two declarations take about two hundred each (183 and 201)
    // there alone occurs nowhere; the note on the text says why
    // unfolding, to `(i : 𝕀) → Id A i [..]`, and `Id A i` is kept under `i` — read back where it
    // walk and 215 k were the allowance the pass's rather than the scan's
    // whole, it is a pattern like any other
    // with `a` ALSO in the result (`Q a`) it is determined, by the result
    ] {
    ] {
    ] {
    ] {
    ];
    ];
    ];
    ];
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
    assert!(
    assert!(b < 3_000, "byResult {b}");
    assert!(ends.1.iter().all(Vec::is_empty));
    assert!(f.steps.elaboration < 5_000, "{f:?}");
    assert!(hs.2.iter().all(Option::is_none), "{:?}", hs.2);
    assert!(m < 4_000, "mixed {m}");
    assert!(w < 2_000 && n < 2_000, "wide {w}, narrow {n}");
    assert!(w.abs_diff(n) < 200, "wide {w}, narrow {n}");
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(a.status, Status::Admitted, "{a:?}");
    assert_eq!(b.status, Status::Admitted, "{b:?}");
    assert_eq!(b.status, Status::Admitted, "{b:?}");
    assert_eq!(bad.errors[0].kind, EK::TypeMismatch, "{bad:?}");
    assert_eq!(bad.status, Status::Rejected, "{bad:?}");
    assert_eq!(big.0.status, Status::Admitted, "{:?}", big.0);
    assert_eq!(big.1.status, Status::Admitted, "{:?}", big.1);
    assert_eq!(both.status, Status::Admitted, "{both:?}");
    assert_eq!(by_result.status, Status::Admitted, "{by_result:?}");
    assert_eq!(c4.status, Status::Admitted, "{c4:?}");
    assert_eq!(c5.status, Status::Admitted, "{c5:?}");
    assert_eq!(capped.status, Status::Admitted, "{capped:?}");
    assert_eq!(capped_h, vec![Some(How::ByResult), None, None]);
    assert_eq!(d.status, Status::Admitted, "{d:?}");
    assert_eq!(d.status, Status::Admitted, "{d:?}");
    assert_eq!(d.status, Status::Admitted, "{d:?}");
    assert_eq!(d.status, Status::Admitted, "{d:?}");
    assert_eq!(d.status, Status::Admitted, "{d:?}");
    assert_eq!(d.status, Status::Admitted, "{d:?}");
    assert_eq!(d.status, Status::Admitted, "{d:?}");
    assert_eq!(d.status, Status::Admitted, "{d:?}");
    assert_eq!(d.status, Status::Admitted, "{d:?}");
    assert_eq!(d4.status, Status::Admitted, "{d4:?}");
    assert_eq!(deep.status, Status::Admitted, "{deep:?}");
    assert_eq!(ends.0, [None, None, None, a, a, None, None]);
    assert_eq!(ends3, [None, None, None, a, a, None]);
    assert_eq!(eta.status, Status::Admitted, "{eta:?}");
    assert_eq!(f.status, Status::Axiom, "{f:?}");
    assert_eq!(fr.status, Status::Admitted, "{fr:?}");
    assert_eq!(g.status, Status::Admitted, "{g:?}");
    assert_eq!(g.status, Status::Admitted, "{g:?}");
    assert_eq!(h, vec![Some(How::ByResult)]);
    assert_eq!(h[0], Some(BY_ARGUMENTS));
    assert_eq!(h[2], Some(BY_ARGUMENTS));
    assert_eq!(h[3], Some(BY_ARGUMENTS));
    assert_eq!(ha, vec![a, a, None, None]);
    assert_eq!(hd, vec![None, None, None, by_the_result, a, None, None]);
    assert_eq!(hd4, vec![Some(BY_ARGUMENTS), None, None]);
    assert_eq!(hl, vec![a, None, Some(How::ByResult), None]);
    assert_eq!(hs.0, by_args);
    assert_eq!(hs.0, vec![a, None, None]);
    assert_eq!(hs.0, vec![a, None, None]);
    assert_eq!(hs.0, vec![a, None]);
    assert_eq!(hs.0, vec![Some(How::ByResult), Some(How::ByResult)]);
    assert_eq!(hs.1, by_args);
    assert_eq!(hs.1, vec![a, a, None]);
    assert_eq!(hs.1, vec![a, None, None]);
    assert_eq!(hs.1, vec![a, None, None]);
    assert_eq!(hs.2, vec![a, a, a, None, None, None]);
    assert_eq!(hs.2, vec![a, None]);
    assert_eq!(hs.3, vec![Some(How::ByResult)]);
    assert_eq!(hsh, vec![a, None, None, None, Some(How::ByResult), None]);
    assert_eq!(hsq, vec![a, Some(How::ByResult), None, None]);
    assert_eq!(join.status, Status::Admitted, "{join:?}");
    assert_eq!(l.status, Status::Unsolved, "{l:?}");
    assert_eq!(late.status, Status::Admitted, "{late:?}");
    assert_eq!(mixed.status, Status::Admitted, "{mixed:?}");
    assert_eq!(mk.status, Status::Admitted, "{mk:?}");
    assert_eq!(nest.status, Status::Admitted, "{nest:?}");
    assert_eq!(nom.status, Status::Admitted, "{nom:?}");
    assert_eq!(open, "{k}");
    assert_eq!(ph.status, Status::Admitted, "{ph:?}");
    assert_eq!(q4.status, Status::Admitted, "{q4:?}");
    assert_eq!(q5.status, Status::Admitted, "{q5:?}");
    assert_eq!(rfl.status, Status::Admitted, "{rfl:?}");
    assert_eq!(shallow.status, Status::Admitted, "{shallow:?}");
    assert_eq!(sig_a.status, Status::Admitted, "{sig_a:?}");
    assert_eq!(sig_a2.status, Status::Admitted, "{sig_a2:?}");
    assert_eq!(sig_c.status, Status::Admitted, "{sig_c:?}");
    assert_eq!(sq.status, Status::Admitted, "{sq:?}");
    assert_eq!(subst.status, Status::Admitted, "{subst:?}");
    assert_eq!(sym.status, Status::Admitted, "{sym:?}");
    assert_eq!(told, [vec![], vec![1], vec![1], vec![], vec![], vec![]]);
    assert_eq!(told.status, Status::Admitted, "{told:?}");
    assert_eq!(tree.status, Status::Admitted, "{tree:?}");
    assert_eq!(tree_h, vec![Some(How::ByResult), Some(How::ByResult)]);
    assert_eq!(u.status, Status::Admitted, "{u:?}");
    assert_eq!(u.status, Status::Unsolved, "{u:?}");
    assert_eq!(use_.status, Status::Admitted, "{use_:?}");
    assert_eq!(use_.status, Status::Admitted, "{use_:?}");
    assert_eq!(use_.status, Status::Admitted, "{use_:?}");
    assert_eq!(use_.status, Status::Admitted, "{use_:?}");
    assert_eq!(usen.status, Status::Admitted, "{usen:?}");
    assert_eq!(usenom.status, Status::Admitted, "{usenom:?}");
    assert_eq!(v.status, Status::Admitted, "{v:?}");
    assert_eq!(v1.status, Status::Admitted, "{v1:?}");
    assert_eq!(with(src, move |c| left_open(c, name)), told);
    assert_eq!(wrong.errors[0].kind, EK::BoundaryMismatch, "{wrong:?}");
    assert_eq!(wrong.status, Status::Rejected, "{wrong:?}");
    c.decls
    es : OddT → EvenT
    ez : EvenT
    for ((name, d, h), (_, want, bound)) in out.iter().zip(expected) {
    for (here, there) in [(0, 1), (1, 0)] {
    for (k, told) in told_by(c, n).iter().enumerate() {
    for (name, text) in [
    for (name, text) in [
    for (name, text) in folded {
    for (name, text) in refused {
    for (name, text, of) in [
    for (name, told, text) in [
    for d in &cheap {
    for d in &ds {
    for d in [&bug, &bug2] {
    for d in [&id, &hd, &compose] {
    for d in [&wide, &narrow, &deeper] {
    for k in 1..=12 {
    let (a, b, hs) = with(&src, |c| {
    let (both, use_) = with(
    let (c4, c5, d4, hd4) = with(&src, |c| {
    let (cheap, paid, hs) = with(&src, |c| {
    let (d, b) = with(&src, |c| (decl(c, "Big"), decl(c, "big")));
    let (d, h) = with(
    let (d, h) = with(
    let (d, h) = with(
    let (d, open) = with(&src, |c| (decl(c, "sig"), left_open(c, "sig")));
    let (ends, ends3, told, use_, deep, shallow, sq, late, hd, hsh, hsq, hl) = with(&src, |c| {
    let (fr, use_) = with(
    let (g, u) = with(
    let (id, hd, compose, hs) = with(&src, |c| {
    let (nest, usen) = with(
    let (nom, usenom) = with(
    let (ph, subst, join) = with(
    let (rfl, sym, use_, hs) = with(&src, |c| {
    let (sig_a, sig_c, bug, bug2, sig_a2, q4, q5, ha) = with(&src, |c| {
    let (tree, tree_h, capped, capped_h) = with(
    let (u, v, wrong) = with(&src, |c| (decl(c, "u"), decl(c, "v"), decl(c, "wrong")));
    let (v1, mk, eta, bad) = with(&src, |c| {
    let (w, n) = (wide.steps.elaboration, narrow.steps.elaboration);
    let (wide, narrow, deeper, by_result, mixed, hs) = with(&src, |c| {
    let a = l
    let a = Some(BY_ARGUMENTS);
    let a = Some(BY_ARGUMENTS);
    let a = Some(BY_ARGUMENTS);
    let a = Some(BY_ARGUMENTS);
    let a = Some(BY_ARGUMENTS);
    let a = Some(BY_ARGUMENTS);
    let b = by_result.steps.elaboration;
    let big = with(
    let by_args = vec![Some(BY_ARGUMENTS), None, None];
    let by_the_result = Some(How::ByResult);
    let class = |how: How| match how {
    let d = decl(c, n);
    let d = with(
    let d = with(
    let d = with(
    let d = with(
    let ds = with(
    let expected: [(&str, Vec<Option<How>>, u64); 5] = [
    let f = with(&src, |c| decl(c, "f"));
    let folded: Vec<(&str, String)> = vec![
    let g = with(
    let l = with(&src, |c| decl(c, "l"));
    let lets: String = (0..24)
    let long = format!("Vec ℕ (let p0 : ℕ = zero in {lets}size p24)");
    let m = mixed.steps.elaboration;
    let mut rows = c.table.rows().map(|(_, g)| g);
    let mut tower = String::from("abbrev U0 : Tr → Cat → Type 0\nU0 t C = Fun C C\n");
    let names = [
    let names = ["behind", "beside", "again", "function", "ends", "looked-up"];
    let nest = format!("{}X{}", "F (".repeat(1000), ")".repeat(1000));
    let numeral = |n: usize| format!("{}zero{}", "suc (".repeat(n), ")".repeat(n));
    let of = |(k, how): (usize, &Option<How>)| {
    let open = (row.telescope.iter().zip(&row.determined))
    let out = with(
    let over = |ty: &str, binder: &str| {
    let pre = "\
    let pre = "\
    let pre = format!(
    let pre = format!(
    let pre = format!(
    let pre = format!(
    let pre = format!(
    let pre = format!(
    let pre = format!(
    let r = Some(How::ByResult);
    let refused = [
    let row = (c
    let row = (rows.find(|g| g.name == n)).unwrap_or_else(|| panic!("no global {n}"));
    let row = c
    let signature = |d: &DeclReport| d.steps.phases.0[0];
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
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!("{PRE}\nabbrev d : {{n : ℕ}} → Vec ℕ (n + n) → ℕ\nd xs = zero\n");
    let src = src.to_string();
    let started = super::OnCpu::start();
    let started = super::OnCpu::start();
    let told = with(&src, move |c| names.map(|n| told_by(c, n).swap_remove(0)));
    let tower = |ty: &str| {
    let tower: String = (0..13)
    os : EvenT → OddT
    row.determined.iter().enumerate().map(of).collect()
    super::with_large_stack(move |_| f(&check_file(&src, antt_terms::StackBudget::UNLIMITED)))
    undetermined(
    undetermined(
    undetermined(
    undetermined(
    undetermined(
    undetermined(
    undetermined(
    undetermined(
    undetermined(
    undetermined(
    undetermined(
    undetermined(
    undetermined(
    undetermined(
    undetermined(
    undetermined(
    undetermined(
    undetermined(
    undetermined(
    undetermined(
    undetermined(
    undetermined(
    undetermined(
    undetermined(
    undetermined(
    undetermined(
    undetermined(
    undetermined(
    undetermined(&src, "d", "{n}");
    undetermined(&src, "lost", "{A}");
    Vec::from_iter(open.map(|x| x.shown().to_string())).join(" ")
    Vec::from_iter(row.determined.iter().map(|how| how.map(class)))
    with(&src, |c| {
    with(&src, |c| {
    with(&src, |c| {
    with(&src, |c| {
    with(&src, |c| {
    with(&src, |c| {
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
    });
    });
    };
    };
    };
    };
  [] : List A
  [] : List A
  abbrev alias : Tag n
  abbrev in-a-block : {{m : ℕ}} → Tg m → ℕ
  abbrev in-a-block : {{X Y : C.Ob}} → C.Hom X Y → D.Hom (F.obj X) (F.obj Y)
  abbrev in-a-collapsing-block : Tg n → ℕ
  abbrev inside : Runs M → Runs M
  abbrev t1 : {{n : ℕ}} → Vec ℕ (idx alias + n) → Tag (idx alias)
  abbrev written : Runs M → Runs M
  act : {{C : Cat}} (F : Fun C C) {{X : C.Ob}} → C.Hom X X → ℕ
  again : A → Fam A B → Fam A B
  alias = record {{ tag = zero }}
  arr : (m n : ℕ) → Arr m n
  arrow : {{C D : Cat}} (F : Fun C D) {{X Y : C.Ob}} → C.Hom X Y → Arrow
  at : (u : Unit {{0}}) → AtUnit u
  at : {{a : A}} → B a → Boxed a → Fam A B
  base : S¹
  boxed : Boxed x
  car : Type 0
  car : Type 0
  car : Type 0
  cons : {n : ℕ} → A → Vec A n → Vec A (suc n)
  data EvenT : Type 0 where
  data OddT : Type 0 where
  El : Ix → Type 0
  field-with-an-implicit : {{A : Type 0}} → A → A
  h : ℕ → Unit {{0}}
  Hom : Ob → Ob → Type 0
  id : {X : Ob} → Hom X X
  in-a-block h = F.map h
  in-a-block y = zero
  in-a-collapsing-block y = zero
  inside r = r
  isZero : IsZero zero
  isZero : IsZero zero
  isZero : IsZero zero
  Ix : Type 0
  keep : (L : Path1 (ℕ → Type 0) K VN) → Keep L
  l : Unit {{0}}
  leaf : (C : Cat) → Tr C
  lf : ℕ → Tr
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]
  loop : Loop F h
  map : {X Y : C.Ob} → C.Hom X Y → D.Hom (obj X) (obj Y)
  mkBig : {{A : Type 0}} → A → Vec ℕ (exp2 sixteen) → Big
  nd : Tr → Tr → Tr
  nil : Vec A zero
  node : {{C : Cat}} (t : Tr C) {{X : C.Ob}} → C.Hom X X → Tr C
  Ob : Type 0
  obj : C.Ob → D.Ob
  on-even (es o) l = on-odd l o
  on-even : {{A : Type 0}} → EvenT → List A → ℕ
  on-even ez l = zero
  on-odd : {{A : Type 0}} → List A → OddT → ℕ
  on-odd l (os e) = on-even e l
  out : {{X : Type 0}} → P X → X
  p : (n : ℕ) → P n
  pnt : car
  pt : car
  pt : car
  pub tag : ℕ
  pub tagAt : ℕ
  q : (n : ℕ) → Q n
  q : (n : ℕ) → Q n
  q : (u : ⊤) → Q u
  r : (s : S¹) → R s
  r : Unit {{0}}
  rel : r A.pt A.pt
  rr : ℕ
  size : ℕ
  suc : ℕ → ℕ
  t1 xs = record {{ tag = zero }}
  tag : ℕ
  tag : ℕ
  tg : Tg n
  tr : TR R
  true false : Bool
  true false : Bool
  true false : Bool
  unbox : A.car
  unbox : A.car
  w : (m : ℕ → ℕ) → W m
  wn : (n : ℕ) → Wn n
  wr : Wr A
  written r = r
  zero : ℕ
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
"),
"),
", numeral(26))),
", numeral(40))),
".into()),
";
";
";
";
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
#[track_caller]
-- a unit field beside a field a projection determines
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! an application left unsolved in synthesized position (§5.4). Each test argues its verdict from
//! classified (by arguments / by the result only) and the classification reaches the report of
//! Determinedness of implicit arguments at the declaration (spec §4.11; `elab::determined`): a
//! determines; what is determined is
//! signature may have an implicit binder that no later explicit argument's type nor the result type
//! what the unifier (s5 §5.3, §5.9) can do at a use.
///
///
///
///
///
///
/// (1) `Reach` meets one term at one depth under
/// (`L`) or in the type of a variable among them (`R`); though the type of a variable among them names an implicit: a type that computes to
/// (`λ f. Vec ℕ (f 1)`) can leave `n` to its report, like `P := λ _. ℕ` does for `P a`.
/// (every pass over the same telescope values; in a bounded pass each scan stops after 25 k steps of
/// (the seplogic port's `{A B} (h : X ⟶ A ×ᵒ B) (f : X ⟶ A) (g : X ⟶ B)`: 8 GiB of
/// (Type 0) (λ T. T × T) X` (and `G`, a universe up) is thirty Σ nodes, each shared by both fields
/// `a`); at a variable of the context around the declaration, here a data type's parameter; past an eliminator, whose motive tells it.
/// `b`, so `{a b}` in `sym` are determined by the path argument (the boundary's faces
/// `C` four definitions down, so the first passes leave it folded and have `C` from `F` only, which comes after `h`: to them `X`
/// `C`, and `X` and `Y` are read off `C.Hom X Y`. Each use below is at variables and leaves nothing unsolved.
/// `D T (λ i. h i)` mentions only `h`; unfolded, `D` applies the line at `0`, which by the TYPE of `h` is `a`. The check does not take that
/// `deeper` needs two unfoldings (`Wrap (Wrap A)`), so the first pass cuts and the second
/// `n + zero` does not reduce: `n` is the scrutinee of the stuck eliminator, and at a use the
/// `narrow` (`Boxed A` first, which settles `A` whole at once).
/// `Runs A` is two Πs and then a type that takes thousands of steps to reach
/// `slow`, `shared` and `dagwalk` each abort at 4.8 GB after ≈11 s under a 10 GB address-space
/// `take : {A} (m : ℕ) {n} → Vec A (m + n) → …` must take `n` explicitly, and the message says why;
/// `zero + n` reduces to `n`: determined.
/// `{A}` is settled by `(a : A)` in the first scan, `{k}` stands
/// `{f g}` are both, hence by arguments.
/// `ℕ` (`G`, and `G'` for an implicit), a function into one, a pair, a declared record, a path. Opened, each text doubled its steps with each
/// A definition applied to arguments that mention no implicit is never unfolded by the check (it
/// A definition stays folded: though a form that the capped search does not read (a path constructor applied) stands among its arguments
/// A definition whose arguments mention an implicit is unfolded only as deep as
/// A hypothesis in the telescope that can never hold does not excuse the implicits BEFORE it: they
/// A known head is held to what an explicit binder is held to (`Walk::supplied`): nothing counts once a function by cases takes
/// A part whose type depends on an earlier part is compared only once those types are equal, so it tells nothing that the earlier part mentions.
/// A path type's FAMILY is searched before its BOUNDARY, and the search stops once every implicit is
/// A probe does not count the motive of an empty type's eliminator beneath a function by cases: `Bg`, which takes 8⁸ steps, stays folded.
/// A record type with NO field — `Prim.Unit`, hereditarily a record of such, or a function into
/// A result type that unfolds to further Πs (`fr : {{n}} → F n` with `F n = (b : Bool) → D b n`): a
/// A use reads its arguments from left to right, so an implicit that an EARLIER explicit argument's type determines
/// A variable applied AS A PATH is, wherever a face of its type holds, what that face states — `(L : Path (ℕ → Type 0) K VN) (i : 𝕀) {n} →
/// a variable the type binds and `(P : (ℕ → ℕ) → Type 0) {n} → P (λ y. h y n zero) → ℕ` passes (the
/// about the SIGNATURE's dimension, where nothing would count anyway: 133 steps (5.3·10⁶ if it is walked).
/// admission.
/// against its faces. A λ with a wrong endpoint is `BoundaryMismatch` at the λ's body.
/// alike, each holding `A` only under a projection, so no leaf settles the record-typed `A` and the
/// alone does not (the message names `p.1`), `p.0.0`, `p.0.1` and `p.1` do for a nested
/// An eliminator stuck on an eliminator stuck on a variable the TYPE binds is as rigid as the
/// An end that would only unblock what an implicit stands under (`h 0 + a`), or tell that its type is a record (`{x : L 0}`), is not read either.
/// An explicit binder APPLIED is an opaque constant to the check, so a λ inside its argument binds
/// An implicit applied to other implicits (`f x`, `f y` in cong's type) is a metavariable
/// An implicit family applied to a LATER EXPLICIT argument of the signature (`{{P : Bool → Type}}
/// An implicit FUNCTION into a record type, met only projected after being applied to variables
/// An implicit occurring nowhere later is rejected AT THE DECLARATION (principle 2), not left to
/// An implicit of record type met only through projections: the unifier splits such a
/// An implicit that only a release would determine is refused, promptly: it stands in the type of `x` under a head that is not yet known when that
/// An implicit under a function defined by cases on an EXPLICIT argument of the signature does not
/// An implicit whose class the scan can no longer change is no reason to open a definition:
/// and writing it by name decides it.
/// application mentions `C`, for which a later argument's type waited.
/// applied to `λ i. zero` solves `a` and `b`; likewise a term checked into a cubical subtype
/// applied to it is no pattern, since a use may have any term there.
/// applied to metavariables at a use, or, where earlier arguments have determined those,
/// are about the type's own dimension, which never blocks a solution); in `rfl` they occur
/// are decided on what determines them up to there (nothing later exists for any use).
/// argument (`(i : 𝕀) → L i n`): the check does not know the faces of the type of `L`.
/// argument type is a thousand applications of an alias `F T = T × T` one inside the other, each
/// argument) it does.
/// arguments determines it — one leaf short does not, and an application to a non-variable is
/// arrivals). All five are admitted, the first four in 437–672 steps, `nested` in 9,010; with every arrival opened
/// as higher-order signatures need; a use whose `P` drops its argument leaves `a` to that use's
/// Beneath a hypothesis that can never hold where it stands, nothing is evaluated:
/// beside it is still named as missing.
/// by which explicit positions each telescope position of the admitted global `n` is told exactly
/// cap with a few hundred steps COUNTED — the walk charged nothing of its own; uncapped, `slow`
/// charged per PASS would die in it and never reach the cheap binder, every pass (215 k); charged
/// charged through the instantiations it forces, stops at the 10⁷-step limit.
/// classifies it; `lost`'s implicit vanishes five definitions deep (`K A = ℕ`): the
/// constructor's TARGET indices (`{n}` of `cons` through `Vec A (suc n)`, and through it the
/// cost: `wide` (`D11 A.car` first — eleven nested definitions, 2¹¹ leaves once unfolded, no two
/// count (the conservative rule, chosen over an every-case refinement that proved to
/// decides. With the cheap binder two aliases deep it is pass 2
/// declaration, with or without implicits around it, for definitions and constructors alike.
/// deep and walks both branches of the hypothesis to the end; the second finds it in `x`'s type,
/// Definitions are unfolded: `Path A a b` is the extension type whose boundary names `a` and
/// determine; under the extension type's OWN dimension (`(i : 𝕀) → A [ i = 0 ↦ a ]` as one
/// determined by arguments, whatever position tells it ([`hows`] drops that, [`told_by`] gives it)
/// determined iff every LEAF occurs projected in pattern position — `p.0` with `p.1` does, `p.0`
/// determines keeps that rule's class and record, whatever else stands in the signature, and a signature that the older rule accepts
/// elaborated, so its `n` occurs nowhere; `c4`'s `F` is refused for standing applied to that λ*, not
/// elimination waits for `?n` instead of determining it (spec §4.11's own example) — rejected.
/// eliminator is stuck on `y`) — the stated price being that a use whose `P` applies the λ
/// endpoint — a definition applied to the implicits, so unfolded (§4.11: "checked with definitions
/// environments of different lengths — a λ's body as the closure, and as the `Ext` node its
/// equation, so the set is kept across them. `slow`'s path family is a Π whose domain is the graph
/// EXACTLY. Each signature below is admitted, each of its implicits determined by arguments; what differs is whether two uses
/// exit can help in any visiting order; `twice`'s graph carries `y` softly (under `◌+◌` by cases
/// fail at each use.
/// finds `A` in `TreeOver A` and never walks the partial element — a tree of 2²⁰ nodes under a face
/// found: `same-tree : {A} {a} → Path (TreeOver A) (fullOver a n20) (fullOver a n20)` finds `A` in
/// function by clauses computing a 2¹⁴-leaf type over the record-typed implicit's projection, so
/// funext) it IS a pattern; and bare in the result's boundary it is result-determined — funext's
/// grow A n20 ]` (a mixed telescope, so `A [ … ]` is the subtype, not the extension type's sugar)
/// how each telescope position of the admitted global `n` was classified
/// hypothesis makes exhaustive — `c4`'s `[ ]`, at `[0 = 1] → [ ]` a λ* over the EMPTY
/// implicit is then taken apart by cases (`dbl (P a)`: `P := suc` gives `suc (suc (dbl ?a))`).
/// In `n + n` the second `n` stands under the eliminator stuck on the first.
/// In the reading with the clause, the passes still give the unbounded walk's classes. In `deep`, `w`'s type holds
/// in the result type only.
/// index is a mismatch located at the application, in the elaborator's words.
/// inner `nil`'s `zero`) is solved at a use, because the elaborator compares the target's indices
/// inner one (nothing a use does makes `k + j` compute when `k` is Π-bound inside the argument).
/// instance became — and must read the instance's extra entry: `sigA` admitted with `{m}` by arguments as the unbounded walk has
/// instance proofs would be unfolded before `f` is reached), and binder order does not decide the
/// instantiates, not variables the type binds — a function by cases on `b` hides `n` exactly as it
/// invariant for splits (the walk panicked on this four-line file). `c5`'s dead text is not
/// is closed: nothing inside can mention one): a `2^16`-sized index costs nothing at the
/// is result-determined like `A`: under 10,000 elaboration steps (the passes re-walk the type, and
/// is solved before a later argument's type is met. As a head it then counts as an explicit binder does: in `map'`, `F` gives
/// it apart, nor in its arguments where it is applied as a path at a dimension that the signature binds; and another implicit
/// it, `A` being settled by then). Searched boundary-first the
/// it, in either order of meeting (`sigC`). (2) Nothing counts under a hypothesis that can never hold: beneath a face (`sigA2`),
/// its head, like a statement that a program runs.
/// its own). So an EXPENSIVE
/// its reason are the unbounded walk's either way.
/// L i n → ℕ` at `i := 0` asks `K n ≡ ℕ` and loses `n` — so its arguments do not count. Nor do they with the dimension bound inside the
/// likewise a type computed by cases on a flag, and an explicit binder whose application to the
/// may be `true` there.
/// may hold at the type's own dimensions, as `i = j` does in `x a i i`. No use could infer `a` there. The same at a constant end, for a head
/// metavariable into one per field when a projection meets it (spec §5.2), recursively, so it is
/// need several side conditions to be sound): Agda-stdlib's
/// No end is released (the module comment of `determined.rs`). `{h : Path T a a}` is determined by `e1`'s type (`h i`, a pattern). `e2`'s
/// no leaf settles it) written BEFORE the binder that settles the implicit one alias deep. The old
/// node, a thousand probes of one node each instead of the i-th probing all i below it (5·10⁵
/// not the unfolded tree (here at Church depth 30 — 2³⁰ leaves read as a tree). `BigDom k X = k
/// Nothing counts in the arguments of a variable that is applied as a path, at whatever dimensions: its type's faces cannot be told, and one
/// Nothing is forced: the type of `y` in `T1` to `T4` is stuck on a dimension of the telescope, and forcing it by an evaluator that does not have
/// nowhere else (`ends`, `ends3`), the declared type of `h` determines it, and a use infers it.
/// occurrence at all (the unifier solves it outright); a unit FIELD of a
/// of the one above; `BigI` shares its `T` below two DISTINCT dimension binders, which add no
/// of the tower's 34 levels, and met the step limit.
/// of which is PROBED for an implicit before it is unfolded — with the probe's answers memoized per
/// on the explicit `m`) so nothing is ever determined early and every level unfolds; and `nested`'s
/// one — has exactly one element up to η, so an implicit of that type is determined with no
/// only as the scrutinee of a stuck `+` and is refused — and the tower `L12 A a` in the result
/// open; `dagwalk` meets the graph in an ARGUMENT with `Y` only in the far endpoint, so no early
/// or by the result type.
/// or takes it out of a subtype, further on.
/// over `X` (unfolded: its argument names an implicit) and whose codomain names `X`; `shared`'s is a
/// pair — and at a use every field is inferred.
/// passes cut until one opens `K`, finds nothing, and rejects it.
/// Past the last implicit binder no type is forced once every implicit is determined by arguments.
/// path type's boundary itself (the kernel's premise, done first), so `{a b} → Path ℕ a b → …`
/// path's ends there. It reads none now (the module comment of `determined.rs`, "No end is released"), and these hold it to that.
/// path, then unbounded, and the first pass whose answer more unfolding cannot change decides
/// per scan, pass 1 stops the dear scan at 25 k, walks on, settles at `Wrap (Boxed A)` and
/// Per §4.11's list a BOUND VARIABLE is a rigid head, an explicit binder of the signature included
/// Principle 5 at the declaration: an occurrence only under a face about a dimension THE
/// projection meets it (`?p := λ y. (?p₀ y , ?p₁ y)`), so every leaf projected after pattern
/// reason. Applied to a variable the type itself binds (`(x : A) → Path B (f x) (g x)` in
/// record-typed implicit no projection reaches is covered the same way, and a non-unit field
/// report (the one stated way an accepted implicit can fail, s4 §4.11).
/// SIGNATURE binds (`A [ i = 0 ↦ a ]` after `(i : 𝕀)`) never solves at a use, so it does not
/// some pass needs — the telescope is examined with at most 1, 2, 4, 8 unfoldings along any
/// stands under a head not yet known in `h`'s type, and only the result type determines it. They must not decide: the folded
/// step: the variables that it examines a type on have no type, so `h @ 0` stays stuck, and `deep` has `a` by its result alone. Where `a` stands
/// steps for this signature; a math library's `{β} {s} (f : α → Multiset β) → bind s f ≡ …` ran to
/// still no pattern.
/// stops at `y` in the first branch, and must still meet the second branch's own binders.
/// SUBTYPE's type before its partial element: `capped : {A} (i : 𝕀) (u : Nat) → TreeOver A [ i = 0 ↦
/// system — and instantiating it under a theory refuting the hypothesis broke the kernel's
/// Texts written against four rules by which the check read the types of variables, after a change had moved a
/// that dimension in scope was a panic; `C`'s takes 2²⁶ steps to force.
/// that place, which the use need not have written. Where that term forgets its argument, the implicit is left to the use's report,
/// that settles, after one more stopped scan.
/// that the signature binds, that an earlier argument makes known, or that the type itself binds, and in a constructor's fields.
/// The allowance, per scan: a binder that is dear to walk and cannot be cut (a
/// the argument of `const` at a position whose type is itself a metavariable) ends unsolved, and
/// the binder, not the order in which the unifier visits a type's parts; a constructor's target indices are one such place),
/// The check reads a field's type, and a data type's telescope, with the solutions shared as in what is admitted.
/// the check reads the arguments of each `both {A} t u` once more, syntactically, before opening
/// The declaration check promises what a use delivers: an implicit field determined by the
/// the elaborator checked that text under the hypothesis, so it may hold a split only the
/// the family (under Π formers once `TreeOver` unfolds) and then `a` at the first leaf of the first
/// the implicit binders of the admitted `n` that its signature does not determine, with a space between them
/// The left-to-right clause is asked only for an implicit that the rule without it leaves undetermined. One that the older rule
/// The price of the left-to-right clause, stated in §4.11's guarantee: the known head is whatever term the earlier argument's TYPE holds at
/// The promise holds for a path given as a λ: the elaborator compares the λ's faces with the
/// the report says why and what edit decides it.
/// The step limit stops the examination of a signature: `G A` unfolds `pick` 2³⁰ times before `A` shows. The refusal says so, and its advice serves.
/// the task's 10 M limit the same way, chasing a `β` its `f` had settled); the verdict and
/// the type binds (`(p y).0`, `(p y).1`): the unifier splits `?p` under its binder when the
/// The walk opens each value NODE once per mode under one theory, so its cost follows the value graph,
/// to a variable; `d4`, with an explicit head there, is admitted (`n` by arguments) — the panic hid an
/// to whatever terms the use has there — not a pattern: Agda's `cong` takes `f` explicitly for this
/// two endpoints are 2²¹ leaves walked whole before `A` is looked for, at over 10⁷ steps: §4.11's
/// Two passes can end a path at different binders. The first does not find `A` two definitions
/// Two records for the tests that follow.
/// type is scanned (`Z3`), or under a face about a dimension of the signature (`Z9`), and a closure applies `x` as a path,
/// type, which mentions `A` alone, stays folded: beneath a closed head only its arguments'
/// unbounded pass opened all 2¹³ applications of the tower looking for `k` (73,910 elaboration
/// unbounded walk opens them all: 30.7 k steps against `narrow`'s 37) costs a few dozen, like
/// under the η-expansion of an under-applied constructor; and a constructor landing at the wrong
/// unfolded"), to a full binary tree of Church depth 20 whose leaves are `l a` under λs and
/// unfolding standing before the argument that determines the implicit cheaply is never made
/// use may apply `fr` past its declared arguments, so those binders are arguments a use
/// variables occur, so opening it could add occurrences of `A` and nothing else. Before, the
/// variables the type binds: rigid, so `a`, which occurs ONLY in the boundary, is still reached and
/// verdict is the same either way, the figure pinned here is the search's cost. Likewise a cubical
/// walk examined the dear binder whole first (115 k steps); a bounded pass whose allowance were
/// was measured reaching the task's 8 GiB store limit after 18 s — and `twice`, whose tree IS
/// What else follows from "No end is released".
/// What the check records beside its verdict: the explicit positions whose types determine an implicit
/// What the left-to-right clause leaves refused. The other implicit is determined only by a LATER argument, or by the SAME one (the grain is
/// where it stands (`q4`), or in one branch only (`q5`).
/// Where the type is told otherwise, a path application computes: at a definition's head, whose declared type is closed (`lemma T a 0` is
/// while it is only applied: `(P : A → Type 0) {a : A} → P a → …` determines `a` — as in Agda, and
/// whole is read once, at the older cost.
/// with one argument at the determining position can differ in the implicit.
/// with the expected type's itself (s4 §4.5 as built; the kernel repeats the comparison) — also
/// would on a declared `(b : Bool)`.
/// §5.4: a result-determined implicit of an application whose type is only synthesized (here:
/// Σ whose last field mentions the graph over `A`, found at its first leaf while `a` is still
/// … (b : Bool) → P b`, an induction principle's motive) is not a pattern a use can count on — `b`
a-family s x = x
a-family s x = x
a-pattern f = zero
abbrev a-family : {{A : Type 0}} {{B : A → Type 0}} (s : (a : A) → B a) {{a : A}} → B a → B a
abbrev a-family : {{A : Type 0}} {{B : A → Type 0}} (s : (a : A) → B a) {{a : A}} → B a → B a
abbrev a-pattern : {{F : ℕ → Type 0}} → ((n : ℕ) → F n) → ℕ
abbrev advised : (A : Type 0) (g : G A) → ℕ
abbrev again : {{n : ℕ}} → Both (Sig (El n) (λ _. Tg n)) (Tg n) → ℕ
abbrev an-end : {{a : ℕ}} (p : (i : 𝕀) → ℕ [ i = 0 ↦ half a ]) (y : Tg a) → ℕ
abbrev Ap : (ℕ → Type 0) → ℕ → Type 0
abbrev Arrs : Cat
abbrev Back : Type 0 → Type 0
abbrev bad : Vec ℕ zero
abbrev bare : {{A : Type 0}} → A → A → A
abbrev behind : {{n : ℕ}} → Sig (El n) (λ _. Tg n) → ℕ
abbrev beside : {{n : ℕ}} → Both (El n) (Tg n) → ℕ
abbrev beside : {{p : ℕ × Unit {{0}}}} → IsZero p.0 → ℕ
abbrev beside-a-new-one : {{P : Type 0 → Type 0}} (w : Keep P) {{X : Type 0}} (h : P X) {{Y : Type 0}} (k : P Y) → X
abbrev Bg : ℕ → Type 0
abbrev big : {{A : Type 0}} → Vec ℕ (exp2 sixteen) → A → A
abbrev BigDom : Nat → Type 0 → Type 0
abbrev BigI : Nat → Type 0 → Type 0
abbrev BigTy : Nat → Type 0 → Type 0
abbrev Bool-ind : {{P : Bool → Type 0}} → P true → P false → (b : Bool) → P b
abbrev both : {A : Type 1} → TreeOver A → TreeOver A → TreeOver A
abbrev both' : {A : Type 1} → TreeOver' A → TreeOver' A → TreeOver' A
abbrev bug : (R : ((i : 𝕀) → ℕ) → Type 0) (Q : Type 0 → Type 0) {{a : ℕ}} {{h : Path {{0}} ℕ a a}} (e1 : R (λ i. h i)) (e2 : let F : ((i : 𝕀) → ℕ) → Type 0 = λ p. (j : 𝕀) → ℕ [ j = 0 ↦ G p | j = 1 ↦ zero ] in Q (D2 (F (λ i. h i)) F)) → ℕ
abbrev bug2 : (R : ((i : 𝕀) → ℕ) → Type 0) (Q : Type 0 → Type 0) {{a : ℕ}} {{h : Path {{0}} ℕ a a}} (e1 : R (λ i. h i)) (e2 : let F : ((i : 𝕀) → ℕ) → Type 0 = λ p. (j : 𝕀) → ℕ [ j = 0 ↦ G p | j = 1 ↦ zero ] in Q (D3 F (F (λ i. h i)))) → ℕ
abbrev by-fields : {{F : Fam}} (i : F.Ix) (g : (j : F.Ix) → F.El j) {{k : F.Ix}} (x : F.El k) → ℕ
abbrev by-its-fields : {{p : ℕ × ℕ}} (x : Tg p.0) (y : Tg p.1) → ℕ
abbrev by-the-result : {{A : Type 0}} → ℕ → List A
abbrev by-the-result : {{P : Type 0 → Type 0}} (w : Keep P) {{X : Type 0}} (h : P X) → X
abbrev by_cases : (n : ℕ) → (m : ℕ) → Path {{0}} ℕ m m
abbrev by_cases : {{n : ℕ}} (x : Vec ℕ (half n)) (y : Tg n) → ℕ
abbrev byResult : {{A : Bund}} → Ent (D11 A.car) (Boxed A)
abbrev c4 : {{F : ([ 0 = 1 ] → [ ]) → Type 0}} → ((u : [ 0 = 1 ] → [ ]) → F ([ ])) → ℕ
abbrev c5 : {{n : ℕ}} → ((u : [ 0 = 1 ] → Vec ℕ n) → ℕ) → ℕ
abbrev capped : {{A : Type 1}} (i : 𝕀) (u : Nat) → TreeOver' A [ i = 0 ↦ grow A n20 ]
abbrev cheap : {{C : Cat}} (w : U12 (lf zero) C) {{X : C.Ob}} (h : C.Hom X X) (F : Fun C C) → Tag C X
abbrev checked : Arr zero zero → Arr zero zero
abbrev collapsing-alias : {{A : Type 0}} (x : K A) (y : List A) → ℕ
abbrev compose : {{A B C : Type 0}} → (B → C) → (A → B) → A → C
abbrev concrete : ℕ → ℕ
abbrev cong : {{A B : Type 0}} {{f : A → B}} {{x y : A}} → Path A x y → Path B (f x) (f y)
abbrev const : {{A B : Type 0}} → A → B → A
abbrev cst : {X : Type 0} → X → BigTy n30 X
abbrev D : (T : Type 0) → ((i : 𝕀) → T) → T
abbrev D : Bool → ℕ → Type 0
abbrev D : {{X : Type 0}} → X → ℕ → Type 0
abbrev D0 : Type 0 → Type 0
abbrev D1 : Type 0 → Type 0
abbrev D10 : Type 0 → Type 0
abbrev D11 : Type 0 → Type 0
abbrev D2 : (n : ℕ) → T n → ℕ → Type 0
abbrev D2 : Type 0 → (((i : 𝕀) → ℕ) → Type 0) → Type 0
abbrev D2 : Type 0 → Type 0
abbrev D3 : (((i : 𝕀) → ℕ) → Type 0) → Type 0 → Type 0
abbrev D3 : Type 0 → Type 0
abbrev D4 : Type 0 → Type 0
abbrev d4 : {{n : ℕ}} (F : ([ 0 = 1 ] → [ ]) → ℕ → Type 0) → ((u : [ 0 = 1 ] → [ ]) → F ([ ]) n) → ℕ
abbrev D5 : Type 0 → Type 0
abbrev D6 : Type 0 → Type 0
abbrev D7 : Type 0 → Type 0
abbrev D8 : Type 0 → Type 0
abbrev D9 : Type 0 → Type 0
abbrev dagwalk : {{X Y : Type 0}} → Path {{1}} (Type 0) (BigDom n30 X) Y → BigDom n30 X → Y
abbrev dbl : ℕ → ℕ
abbrev dbl : ℕ → ℕ
abbrev dearThenCheap : {{A : Bund}} → T fourteen A.car → Wrap (Boxed A) → ℕ
abbrev dearThenCheap2 : {{A : Bund}} → T fourteen A.car → Wrap (Wrap (Boxed A)) → ℕ
abbrev deep : {{C : Cat}} (w : W4 C) {{X : C.Ob}} (h : C.Hom X X) (F : Fun C C) → C.Hom X X
abbrev deeper : {{A : Type 0}} → Wrap (Wrap A) → A
abbrev DQ : (i : 𝕀) (Q : ([ i = 1 ] → ℕ) → Type 0) (n : ℕ) → Type 0
abbrev e : {{n m : ℕ}} → Vec ℕ (n + m) → ℕ
abbrev El : ℕ → Type 0
abbrev ends : {{a b : ℕ}} → Path ℕ a b → ℕ
abbrev ends : {{n : ℕ}} → Path (El n → ℕ) (λ _. n) (λ _. n) → ℕ
abbrev Ent : Type 0 → Type 0 → Type 0
abbrev eta : Vec ℕ zero → Vec ℕ (suc zero)
abbrev exactly : {{P : Type 0 → Type 0}} (w : Keep P) {{X : Type 0}} (h : P X) (x : X) → ℕ
abbrev exp2 : ℕ → ℕ
abbrev F : Type 0 → Type 0
abbrev f : {a b : ℕ} → (h : Path {0} ℕ zero zero) → (i : 𝕀) → (y : T (h i)) → P a → D2 (h i) y a → Q b
abbrev f : {c : ℕ} {m : ℕ → ℕ} {a : ℕ} (x : Path {0} ℕ (m a) (m a)) (u : W m) (v : P c) (R' : ℕ → Type 0) (e : R' (D3 c ℕ (λ i. x i))) → ℕ
abbrev f : {c a : ℕ} (i : 𝕀) (x : (j : 𝕀) → (ℕ [ j = i ↦ a ])) (v : P c) (R' : ℕ → Type 0) (e : R' (D4 c ℕ i (λ k. x k))) → ℕ
abbrev f : {{a b : ℕ}} → (i : 𝕀) → (y : R (loop i)) → P a → Tree ({}) i y a → Q b
abbrev f : {{a b : ℕ}} → P a → ((x : H (pw ({}))) → D x a) → Q b
abbrev f : {{n : ℕ}} → ((k j : ℕ) → Vec ℕ ((k + j) + n)) → ℕ
abbrev F : ℕ → Type 0
abbrev first : {{A : Type 0}} → A → A → A
abbrev forgets : ℕ → ℕ
abbrev fourteen : ℕ
abbrev fr : {{n : ℕ}} → F n
abbrev fullOver : {A : Type 1} → A → Nat → TreeOver A
abbrev fun : {{g : ℕ → Unit {{0}}}} → ℕ
abbrev function : {{n : ℕ}} → ((x : El n) → On x × Tg n) → ℕ
abbrev funext : {{A B : Type 0}} {{f g : A → B}} → ((x : A) → Path B (f x) (g x)) → Path (A → B) f g
abbrev G : ((i : 𝕀) → ℕ) → ℕ
abbrev g : (P : (ℕ → ℕ) → Type 0) {{n : ℕ}} → P (λ y. h y n zero) → ℕ
abbrev G : Type 0 → Type 0
abbrev G : Type 1 → Nat' → Type 1
abbrev g : {{L : Path1 (ℕ → Type 0) K VN}} (w : Keep L) (i : 𝕀) {{n : ℕ}} → L i n → ℕ
abbrev g : {{n : ℕ}} → G n
abbrev G : ℕ → Type 0
abbrev G : ℕ → Type 0
abbrev G1 : (ℕ → Type 0) → ℕ → Type 0
abbrev G2 : Type 0 → ℕ → Type 0
abbrev G3 : Type 0 → ℕ → Type 0
abbrev G4 : (ℕ → Type 0) → Type 0 → ℕ → Type 0
abbrev grow : (A : Type 1) → Nat → TreeOver' A
abbrev H : ℕ → Type 0
abbrev h : ℕ → ℕ → ℕ → ℕ
abbrev half : {{p : ℕ × Unit {{0}}}} → ℕ
abbrev half : ℕ → ℕ
abbrev half2 : {{p : ℕ × Unit {{0}}}} → AtUnit p.1 → ℕ
abbrev hd : {{A : Type 0}} {{n : ℕ}} → Vec A (suc n) → A
abbrev id {{ℓ}} : {{A : Type ℓ}} → A → A
abbrev idn : ℕ → ℕ
abbrev idx : {{k : ℕ}} → Tag k → ℕ
abbrev Idℕ : Fun ℕCat ℕCat
abbrev in-the-result : {{C : Cat}} (F : Fun C C) {{X : C.Ob}} → C.Hom X X
abbrev inner-head : {{a : ℕ}} (x : (P : ℕ → ⊤) → Q (P a)) → ℕ
abbrev K : Type 0 → Type 0
abbrev K : Type 0 → Type 0
abbrev K : ℕ → Type 0
abbrev K : ℕ → Type 0
abbrev K : ℕ → ℕ
abbrev KN : ℕ → Type 0
abbrev KT : Type 0 → ℕ → Type 0
abbrev l : ℕ
abbrev later : {{A : Type 0}} → A → Id ℕ (pow 30) zero
abbrev leafAt : {A : Type 1} → A → TreeOver A
abbrev line : {{a : ℕ}} → ((i : 𝕀) → ℕ [ i = 0 ↦ a ]) → ℕ
abbrev looked-up : {{A : Type 0}} ⦃o : Cl A⦄ → Sig (El o.size) (λ _. Both A A) → ℕ
abbrev looks-ahead : (w : Keep List) → ℕ → ℕ
abbrev Loop : ℕ → Type 0
abbrev lost : {{A : Type 0}} → Wrap (Wrap (Wrap (Wrap (K A)))) → ℕ
abbrev m2 : Nat'
abbrev m30 : Nat'
abbrev m5 : Nat'
abbrev map' : {{C D : Cat}} (F : Fun C D) {{X Y : C.Ob}} → C.Hom X Y → D.Hom (F.obj X) (F.obj Y)
abbrev map' : {{C D : Cat}} (F : Fun C D) {{X Y : C.Ob}} → C.Hom X Y → D.Hom (F.obj X) (F.obj Y)
abbrev mixed : {{A : Bund}} {{r : A.car → A.car → Type 0}} → Boxed A → D11 A.car → r A.pt A.pt → RelW A r
abbrev mk : ℕ → Vec ℕ (suc zero)
abbrev mul : Nat → Nat → Nat
abbrev mul : Nat → Nat → Nat
abbrev mul : ℕ → ℕ → ℕ
abbrev mul' : Nat' → Nat' → Nat'
abbrev mutual
abbrev n10 : Nat
abbrev n10 : Nat
abbrev n2 : Nat
abbrev n2 : Nat
abbrev n20 : Nat
abbrev n3 : Nat
abbrev n30 : Nat
abbrev n5 : Nat
abbrev n5 : Nat
abbrev n8 : ℕ
abbrev named : ℕ → ℕ
abbrev narrow : {{A : Bund}} → Boxed A → D11 A.car → ℕ
abbrev Nat : Type 2
abbrev Nat : Type 3
abbrev Nat' : Type 3
abbrev nested : {{X : Type 0}} → {nest} → X → X
abbrev never : {{A : Type 0}} (i : 𝕀) → [ i = 0 ] → [ i = 1 ] → [ ]
abbrev none : {{A : Type 0}} → List A
abbrev one : {{A : Type 0}} (g : G A) → ℕ
abbrev Op : Tr → Cat → Cat
abbrev paid : {{M : Type 0}} → Back M
abbrev Path {ℓ} : (A : Type ℓ) → A → A → Type ℓ
abbrev Path {ℓ} : (A : Type ℓ) → A → A → Type ℓ
abbrev Path1 : (A : Type 1) → A → A → Type 1
abbrev Path1 : (A : Type 1) → A → A → Type 1
abbrev Path1 : (A : Type 1) → A → A → Type 1
abbrev pick : ℕ → Type 0 → Type 0
abbrev pick : ℕ → Type 0 → Type 0
abbrev pow : ℕ → ℕ
abbrev projected : {{R : Pt}} (x : R.car) (y : TR R) → ℕ
abbrev pub D : (T : Type 0) → ((i : 𝕀) → T) → T
abbrev pub deep : (T : Type 0) (R : ((i : 𝕀) → T) → Type 0) (Q : T → Type 0) {{a : T}} {{h : Path {{0}} T a a}} (e1 : R (λ i. h i)) (e2 : Wr (Q (D T (λ i. h i)))) → Q a
abbrev pub ends : (T : Type 0) (R : ((i : 𝕀) → T) → Type 0) (Q : T → Type 0) {{a : T}} {{h : Path {{0}} T a a}} (e1 : R (λ i. h i)) (e2 : Q (D T (λ i. h i))) → T
abbrev pub ends3 : (T : Type 0) (R : ((i : 𝕀) → T) → Type 0) (Q : T → Type 0) {{a : T}} {{h : Path {{0}} T a a}} (e : R (λ i. h i) × Q (D T (λ i. h i))) → T
abbrev pub G : Type 0 → Type 0
abbrev pub Id : (A : Type 0) → 𝕀 → Type 0
abbrev pub late : {{A : Type 0}} (w : W (G A)) {{n : ℕ}} (x : A) → Tag n
abbrev pub rfl : {{A : Type 0}} {{a : A}} → Path A a a
abbrev pub shallow : {{T : Type 0}} (Q : T → Type 0) (t : T) (q : Path {{0}} T t t) {{a : T}} (e : Wr (Q (D T (λ i. q i)))) → TagAt T a
abbrev pub Sq : (A : Type 0) → A → A → Type 0
abbrev pub sq : {{A : Type 0}} {{n : ℕ}} (a : A) → Sq A a a → Tag n
abbrev pub sym : {{A : Type 0}} {{a b : A}} → Path A a b → Path A b a
abbrev pub told : (T : Type 0) (R : ((i : 𝕀) → T) → Type 0) (Q : T → Type 0) (a : T) {{h : Path {{0}} T a a}} (e1 : R (λ i. h i)) (e2 : Q (D T (λ i. h i))) → T
abbrev pub W : Type 0 → Type 0
abbrev pub Wr : Type 0 → Type 0
abbrev pub «use» : (T : Type 0) (R : ((i : 𝕀) → T) → Type 0) (Q : T → Type 0) (t : T) (q : Path {{0}} T t t) (r : R (λ i. q i)) (e : Q (D T (λ i. q i))) → T
abbrev pub «use» : Path ℕ zero zero
abbrev pw : ℕ → ℕ
abbrev q4 : {{n : ℕ}} (i : 𝕀) → ((p : [ i = 0 ∧ i = 1 ] → Vec ℕ n) → ℕ) → ℕ
abbrev q5 : {{n : ℕ}} (i : 𝕀) → [ (i = 0) ∨ (i = 1) ] → ([ i = 1 ] → Vec ℕ n) → ℕ
abbrev refl {ℓ} : {A : Type ℓ} {a : A} → Path {ℓ} A a a
abbrev refl {ℓ} : {A : Type ℓ} {a : A} → Path {ℓ} A a a
abbrev rfl : {{A : Type 0}} {{a : A}} → Path A a a
abbrev Runs : Type 0 → Type 0
abbrev same : {{B : Type 0}} → B → B
abbrev same-tree : {{A : Type 1}} {{a : A}} → Path {{2}} (TreeOver A) (fullOver a n20) (fullOver a n20)
abbrev sealed-head : {{A : Type 0}} (x : Sealed A) (y : List A) → ℕ
abbrev shared : {{A : Type 1}} {{a : A}} → Path {{2}} ((T : Type 1) × T × (G A m30 → G A m30)) (A , a , λ g. g) (A , a , λ g. g) → A
abbrev sigA : {{k m : ℕ}} (v : Vec ℕ k) (t : let P : ℕ → Type 0 = λ x. (i : 𝕀) → ℕ [ i = 0 ↦ x | i = 1 ↦ x ] in let E : Type 0 = P m in G1 P k × G2 E k × G3 E k) → ℕ
abbrev sigA2 : {{k m : ℕ}} (i : 𝕀) (Q : ([ i = 1 ] → ℕ) → Type 0) (P : ℕ → Type 0) (x : [ i = 0 ] → DQ i Q k → P k) (y : Vec ℕ m) → ℕ
abbrev sigC : {{k m : ℕ}} (v : Vec ℕ k) (t : let P : ℕ → Type 0 = λ x. (i : 𝕀) → ℕ [ i = 0 ↦ x | i = 1 ↦ x ] in let E : Type 0 = P k in G2 E k × G4 P E k × Vec ℕ m) → ℕ
abbrev six : ℕ
abbrev sixteen : ℕ
abbrev slow : {{X : Type 0}} {{x : X}} → Path {{0}} (BigTy n30 X) (cst x) (cst x)
abbrev split : {{A : Type 0}} (i : 𝕀) → [ (i = 0) ∨ (i = 1) ] → (x : Wrap (Wrap A)) → (y : ℕ) → (z : Vec ℕ y) → ℕ
abbrev split : {{C : Cat}} {{X : C.Ob}} (i : 𝕀) → [ (i = 0) ∨ (i = 1) ] → (h : [ i = {there} ] → C.Hom X X) → (F : Fun C C) → (h2 : [ i = {here} ] → C.Hom X X) → ℕ
abbrev split-alike : {{a : ℕ}} (i : 𝕀) → [ (i = 0) ∨ (i = 1) ] → (y : Tg a) → ℕ
abbrev split-apart : {{a : ℕ}} (i : 𝕀) → [ (i = 0) ∨ (i = 1) ] → (x : [ i = 0 ] → Tg a) → (y : Tg a) → ℕ
abbrev supplied-head : (P : ℕ → Type 0) {{a : ℕ}} (x : P a) → ℕ
abbrev supplied-then-exact : (P : ℕ → Type 0) {{a : ℕ}} (x : P a) (y : Tg a) → ℕ
abbrev synthesized : (G : Fun Arrs Arrs) → Arr zero zero → Arr (G.obj zero) (G.obj zero)
abbrev T : Bool → ℕ → Type 0
abbrev T : ℕ → Type 0 → Type 0
abbrev through-an-alias : {{A : Type 0}} {{a b : A}} → Path A a b → ℕ
abbrev times : ℕ → ℕ → ℕ
abbrev tip : {A : Type 1} → TreeOver' A
abbrev top : {{M : Type 0}} (x : M) → Runs M → Runs M
abbrev TreeOver : Type 1 → Type 2
abbrev TreeOver' : Type 1 → Type 2
abbrev twice : {{X : Type 0}} (m : ℕ) {{y : ℕ}} → Path {{1}} (Type 0) (BigI n30 (Vec X (m + y))) (Vec X y) → ℕ
abbrev two : {{A B : Type 0}} (g : G A) → B → ℕ
abbrev two : {{t : Two}} → ℕ
abbrev two-implicits : {{a b : ℕ}} (x : Ap (λ _. ℕ) b) (y : Tg a) (z : Tg b) → ℕ
abbrev u : ℕ
abbrev u : ℕ
abbrev uncong : {{A B : Type 0}} {{f : A → B}} {{x y : A}} → Path B (f x) (f y) → Path A x y → ℕ
abbrev under-a-constant-λ : {{a : ℕ}} (x : Ap (λ _. ℕ) a) (y : Tg a) → ℕ
abbrev under-formers : {{A : Type 0}} {{n : ℕ}} → ℕ → Vec A (suc n) → ℕ
abbrev unit : {{u : Unit {{0}}}} → ℕ → ℕ
abbrev use-a-family : {{A : Type 0}} (B : A → Type 0) (s : (a : A) → B a) (a : A) → B a → B a
abbrev use-act : (r : Acts) {{C : Cat}} (F : Fun C C) (x : C.Ob) → C.Hom x x → ℕ
abbrev use-arrow : {{C : Cat}} (F : Fun C C) (x : C.Ob) → C.Hom x x → Arrow
abbrev use-in-a-block : {{C : Cat}} (F : Fun C C) (x y : C.Ob) → C.Hom x y → C.Hom (F.obj x) (F.obj y)
abbrev use-in-the-result : {{C : Cat}} (F : Fun C C) (x : C.Ob) → C.Hom x x
abbrev use-Loop : {{C : Cat}} (F : Fun C C) (x : C.Ob) (h : C.Hom x x) → Loop F h
abbrev use-map' : {{C : Cat}} (F : Fun C C) (x y : C.Ob) → C.Hom x y → C.Hom (F.obj (F.obj x)) (F.obj (F.obj y))
abbrev use-node : {{C : Cat}} (t : Tr C) (x : C.Ob) → C.Hom x x → Tr C
abbrev useBeside : ℕ
abbrev useFun : ℕ
abbrev useG : Vec ℕ zero → ℕ
abbrev useTwo : ℕ
abbrev useUnit : ℕ
abbrev useWrap : ℕ
abbrev v : ℕ
abbrev v1 : Vec ℕ (suc zero)
abbrev VN : ℕ → Type 0
abbrev VN : ℕ → Type 0
abbrev VN : ℕ → Type 0
abbrev W1 : Cat → Type 0
abbrev W2 : Cat → Type 0
abbrev W3 : Cat → Type 0
abbrev W4 : Cat → Type 0
abbrev waits-twice : {{C : Cat}} {{X : C.Ob}} (h1 : C.Hom X X) (w : W4 C) {{Y : C.Ob}} (h2 : C.Hom Y Y) (F : Fun C C) → C.Hom X X × C.Hom Y Y
abbrev wide : {{A : Bund}} → D11 A.car → Boxed A → ℕ
abbrev Wrap : Type 0 → Type 0
abbrev Wrap : Type 0 → Type 0
abbrev Wrap : Type 0 → Type 0
abbrev wrap : {{w : Wrap × ℕ}} → IsZero w.1 → ℕ
abbrev wrong : Path ℕ zero (suc zero)
abbrev ℕCat : Cat
abbrev ◌+◌ : ℕ → ℕ → ℕ
advised A g = zero
again x = zero
an-end p y = zero
Ap F n = F n
Arrs = record {{ Ob = ℕ ; Hom = Arr ; id = λ {{X}}. arr X X }}
axiom f : {{x : ℕ}} (e : Empty) → Wr (Bg (elim (let w : KT ℕ x = elim e [ ] in w) [ zero ↦ zero | suc _ ↦ zero ])) → Vec ℕ x → ℕ
Back A = pick (times six (times six six)) (A → A)
bad = cons zero nil
bare x y = x
behind x = zero
beside x = zero
beside z = zero
beside-a-new-one w h k = w.out h
Bg a = Loop (mul (mul (mul n8 n8) (mul n8 n8)) (mul (mul n8 n8) (mul n8 n8)))
big v a = a
BigDom k X = k (Type 0) (λ T. T × T) X
BigI k E = k (Type 0) (λ T. ((i : 𝕀) → T [ ]) × ((j : 𝕀) → T [ ])) E
BigTy k X = BigDom k X → X
Bool-ind t f false = f
Bool-ind t f true = t
both t u = λ T n l. n (t T n l) (u T n l)
both' t u = λ T n l e. n (t T n l e) (u T n l e)
bug R Q e1 e2 = zero
bug2 R Q e1 e2 = zero
by-fields i g x = zero
by-its-fields x y = zero
by-the-result n = []
by-the-result w h = w.out h
by_cases (suc n) m = λ i. m
by_cases x y = zero
by_cases zero m = λ i. m
byResult {{A}} d = record {{ unbox = A.pt }}
c4 g = zero
c5 g = zero
capped {{A}} i u = grow A n20
cheap w h F = record {{ tag = zero }}
checked h = map' (record {{ obj = λ x. x ; map = λ f. f }}) h
collapsing-alias x y = zero
compose g f x = g (f x)
concrete z = map' Idℕ z
cong {{f}} p = λ i. f (p i)
const a b = a
const BY_ARGUMENTS: How = How::ByArguments(Told::BY_NONE);
const CATS: &str = "\
const PRE: &str = "\
cst x = λ _. x
D false n = ℕ
D T q = q 0
D T q = q 0
D true n = Vec ℕ n → ℕ
D x a = ℕ
D0 X = X
D1 X = (x : D0 X) × D0 (X × ℕ)
D10 X = (x : D9 X) × D9 (X × ℕ)
D11 X = (x : D10 X) × D10 (X × ℕ)
D2 n x a = ℕ
D2 X = (x : D1 X) × D1 (X × ℕ)
D2 X F = X
D3 c T l = l 0
D3 F X = X
D3 X = (x : D2 X) × D2 (X × ℕ)
D4 c T i l = l i
d4 F g = zero
D4 X = (x : D3 X) × D3 (X × ℕ)
D5 X = (x : D4 X) × D4 (X × ℕ)
D6 X = (x : D5 X) × D5 (X × ℕ)
D7 X = (x : D6 X) × D6 (X × ℕ)
D8 X = (x : D7 X) × D7 (X × ℕ)
D9 X = (x : D8 X) × D8 (X × ℕ)
dagwalk p v = coe 0 1 (i. p i) v
data Arr : ℕ → ℕ → Type 0 where
data Arrow : Type 1 where
data AtUnit : Unit {{0}} → Type 0 where
data Big : Type 1 where
data Bool : Type 0 where
data Bool : Type 0 where
data Bool : Type 0 where
data Both (A B : Type 0) : Type 0 where
data Boxed {{A : Type 0}} (x : A) : Type 0 where
data D {{n : ℕ}} (v : Vec ℕ n) : {long} → Type 0 where\n"
data Empty : Type 0 where
data Fam (A : Type 0) (B : A → Type 0) : Type 0 where
data IsZero : ℕ → Type 0 where
data IsZero : ℕ → Type 0 where
data IsZero : ℕ → Type 0 where
data Keep : Path1 (ℕ → Type 0) K VN → Type 1 where
data List (A : Type 0) : Type 0 where
data List (A : Type 0) : Type 0 where
data Loop {{C : Cat}} (F : Fun C C) {{X : C.Ob}} (h : C.Hom X X) : Type 0 where
data On {{A : Type 0}} (a : A) : Type 0 where
data P : ℕ → Type 0 where
data Q : ℕ → Type 0 where
data Q : ℕ → Type 0 where
data Q : ⊤ → Type 0 where
data R : S¹ → Type 0 where
data Sig (A : Type 0) (B : A → Type 0) : Type 0 where
data Tg (n : ℕ) : Type 0 where
data Tg (n : ℕ) : Type 0 where
data TR (R : Pt) : Type 0 where
data Tr : Cat → Type 1 where
data Tr : Type 0 where
data Vec (A : Type 0) : ℕ → Type 0 where
data W : (ℕ → ℕ) → Type 0 where
data Wn : ℕ → Type 0 where
data Wr (A : Type 0) : Type 0 where
data ℕ : Type 0 where
dbl (suc n) = suc (suc (dbl n))
dbl (suc n) = suc (suc (dbl n))
dbl (suc n) = suc (suc (dbl n))
dbl zero = zero
dbl zero = zero
dbl zero = zero
dearThenCheap t w = zero
dearThenCheap2 t w = zero
deep T R Q {{a = a}} {{h = h}} e1 e2 = e2.0
deep w h F = h
deeper w = w.0.0
DQ i Q n = Q n
e xs = zero
El (suc n) = ℕ × ℕ
El zero = ℕ
ends T R Q {{a = a}} {{h = h}} e1 e2 = a
ends x = zero
ends {{a}} p = a
ends3 T R Q {{a = a}} {{h = h}} e = a
Ent P Q = P → Q
eta = cons zero
exactly w h x = zero
exp2 (suc n) = dbl (exp2 n)
exp2 zero = suc zero
f g = zero
f i x v R' e = zero
F n = (b : Bool) → D b n
F T = T × T
f x u v R' e = zero
f {a} {b} h i y t u = q b
f {{a}} {{b}} i y x t = q b
f {{a}} {{b}} t u = q b
first a b = a
fn a_bounded_pass_does_not_class_by_the_result_what_a_deeper_pass_finds_under_a_known_head() {
fn a_dear_scan_is_stopped_at_its_allowance_and_the_pass_walks_on() {
fn a_definition_is_not_opened_for_what_a_variables_type_names() {
fn a_face_about_the_signatures_own_dimension_does_not_determine() {
fn a_function_by_cases_on_an_explicit_argument_hides_the_implicit() {
fn a_function_into_a_record_projected_after_pattern_arguments() {
fn a_known_head_keeps_the_side_conditions_of_an_explicit_binder() {
fn a_lambda_into_a_path_type_determines_the_endpoints() {
fn a_lambda_under_an_explicit_head_binds_a_variable_the_type_binds() {
fn a_long_type_is_not_written_out_to_be_judged() {
fn a_nested_stuck_eliminator_on_inner_variables_is_rigid() {
fn a_path_type_s_family_is_searched_before_its_boundary() {
fn a_probe_passes_over_an_empty_eliminator_beneath_a_function_by_cases() {
fn a_record_typed_implicit_through_projections() {
fn a_result_determined_implicit_in_synthesized_position_is_reported_as_such() {
fn a_settled_implicit_is_no_reason_to_open_a_definition() {
fn a_shared_value_is_opened_once() {
fn a_step_limit_stops_the_examination_of_a_signature() {
fn a_type_that_can_decide_nothing_is_not_forced() {
fn a_variable_applied_as_a_path_hides_its_arguments() {
fn aliases_count_through_their_bodies_and_result_only_implicits_are_classified() {
fn an_end_that_only_a_paths_type_states_is_not_released() {
fn an_explicit_binder_applied_to_the_implicit_is_rigid() {
fn an_implicit_applied_to_an_explicit_argument_is_not_determined() {
fn an_implicit_before_a_dead_hypothesis_is_still_checked() {
fn an_implicit_field_determined_by_the_target_is_inferred_at_a_use() {
fn an_implicit_head_is_a_pattern_only_over_variables_the_type_binds() {
fn an_implicit_occurring_nowhere_is_rejected_at_the_declaration() {
fn an_implicit_of_a_type_with_one_element_is_determined_vacuously() {
fn an_implicit_that_an_earlier_argument_determines_is_a_known_head() {
fn an_implicit_that_no_earlier_argument_determines_still_hides_what_stands_under_it() {
fn an_implicit_under_an_eliminator_that_is_stuck_on_an_implicit_is_not_determined() {
fn binders_of_an_unfolded_result_type_are_use_instantiated() {
fn closed_subterms_are_not_unfolded() {
fn decl(c: &Checked, n: &str) -> DeclReport {
fn definitions_are_unfolded_only_as_deep_as_determinedness_needs() {
fn hows(c: &Checked, n: &str) -> Vec<Option<How>> {
fn implicits_in_pattern_position_of_later_arguments_are_determined_by_arguments() {
fn left_open(c: &Checked, n: &str) -> String {
fn nothing_beneath_a_dead_hypothesis_is_evaluated() {
fn nothing_counts_in_the_arguments_of_a_variable_that_is_applied_as_a_path() {
fn passes_that_end_a_branch_at_different_binders_replay_the_same_telescope() {
fn the_positions_that_determine_an_implicit_exactly_are_recorded() {
fn the_scrutinee_of_a_stuck_eliminator_is_not_a_pattern() {
fn told_by(c: &Checked, n: &str) -> Vec<Vec<usize>> {
fn undetermined(src: &str, name: &'static str, told: &str) {
fn what_a_known_head_forgets_is_left_to_the_uses_report() {
fn what_can_add_nothing_is_judged_by_reach() {
fn what_stands_behind_a_part_that_mentions_it_is_not_recorded() {
fn what_the_older_rule_determines_keeps_its_class_its_record_and_its_cost() {
fn with<R: Send + 'static>(src: &str, f: impl FnOnce(&Checked) -> R + Send + 'static) -> R {
forgets z = a-family idn z
fourteen = suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))))))
fr = elim [ true ↦ λ v. zero | false ↦ zero ]
fullOver {A} a k = k (TreeOver A) (λ t. both t t) (leafAt a)
fun = zero
function x = zero
funext h = λ i x. h x i
g = λ v. zero
G A = pick (pow 30) A
G A k = k (Type 1) (λ t. t × t) A
G n = Vec ℕ n → ℕ
G n = ℕ
g P x = zero
G q = q 0
g w i x = zero
G X = X
G1 P y = ℕ
G2 T y = ℕ
G3 T y = T
G4 P T y = ℕ
grow A k = k (TreeOver' A) (λ t. both' t t) tip
h (suc k) a b = h k b a
H (suc n) = H n
H zero = ℕ
h zero a b = a
half (suc (suc n)) = suc (half n)
half (suc zero) = zero
half = zero
half zero = zero
half2 a = zero
hd (cons x r) = x
Id A i = A
id x = x
idn n = n
idx {{k = k}} t = k
Idℕ = record {{ obj = λ X. X ; map = λ f. f }}
in-the-result {{C = C}} F = C.id
infixl 6 ◌+◌
inner-head x = zero
K A = ℕ
K m = ℕ
K m = ℕ
K n = zero
K X = ℕ
KN n = ℕ
KT A n = A
l = const zero rfl
late {{A}} w {{n}} x = record {{ tag = zero }}
later a = refl
leafAt a = λ T n l. l a
lemma : (T : Type 0) (a : T) → Path {{0}} T a a
lemma T a = λ i. a
line l = l 1
looked-up x = zero
looks-ahead w = same (first (by-the-result w none) (λ n. n))
Loop (suc n) = Loop n
Loop zero = ℕ
lost w = zero
m2 = λ N s z. s (s z)
m30 = mul' (λ N s z. s (s (s z))) (mul' m2 m5)
m5 = λ N s z. s (s (s (s (s z))))
map' F h = F.map h
map' F h = F.map h
mixed {{A}} {{r}} b d p = record {{ rel = p }}
mk = λ x. cons x nil
mod _ (M : Type 0) (x : M) where
mod _ {{C D : Cat}} (F : Fun C D) where
mod _ {{M : Type 0}} (x : M) where
mod _ {{n : ℕ}} (x : KN n) where
mod _ {{n : ℕ}} (x : Tg n) where
mod _ {{n : ℕ}} where
mul (suc n) m = m + mul n m
mul a b = λ N s z. a N (b N s) z
mul a b = λ N s z. a N (b N s) z
mul zero m = zero
mul' a b = λ N s z. a N (b N s) z
mutual
n10 = mul n2 n5
n10 = mul n2 n5
n2 = λ N s z. s (s z)
n2 = λ N s z. s (s z)
n20 = mul n2 n10
n3 = λ N s z. s (s (s z))
n30 = mul n3 n10
n5 = λ N s z. s (s (s (s (s z))))
n5 = λ N s z. s (s (s (s (s z))))
n8 = suc (suc (suc (suc (suc (suc (suc (suc zero)))))))
named z = a-family idn {{a = zero}} z
narrow b r = zero
Nat = (N : Type 1) → (N → N) → N → N
Nat = (N : Type 2) → (N → N) → N → N
Nat' = (N : Type 2) → (N → N) → N → N
nested p x = x
never i = [ i = 0 ↦ [ ] ]
none = []
one g = zero
Op t C = record {{ Ob = C.Ob ; Hom = λ x y. ℕ ; id = zero }}
paid = λ m. m
Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]
Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]
Path1 A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]
Path1 A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]
Path1 A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]
pick (suc n) A = pick n A
pick (suc n) A = pick n A
pick zero A = A
pick zero A = A
pow (suc n) = pow n + pow n
pow zero = suc zero
projected x y = zero
pub record Tag (n : ℕ) : Type 0 where
pub record TagAt (T : Type 0) (a : T) : Type 0 where
pw (suc n) = dbl (pw n)
pw zero = suc zero
q4 i g = zero
q5 i u = zero
record Acts : Type 1 where
record Boxed (A : Bund) : Type 0 where
record Boxed (A : Bund) : Type 0 where
record Bund : Type 1 where
record Bund : Type 1 where
record Cat : Type 1 where
record Cl (A : Type 0) : Type 0 where
record Fam : Type 1 where
record Fun (C D : Cat) : Type 0 where
record Holds : Type 1 where
record Keep (P : Type 0 → Type 0) : Type 1 where
record Pt : Type 1 where
record R : Type 0 where\n  f : {{n : ℕ}} → Vec ℕ n → {long}\n
record Rc (n : ℕ) : Type 0 where
record RelW (A : Bund) (r : A.car → A.car → Type 0) : Type 0 where
record Tag (C : Cat) (X : C.Ob) : Type 0 where
record Tag (n : ℕ) : Type 0 where
record Two : Type 0 where
record Wrap : Type 0 where
record ⊤ : Type 0 where
refl {a = a} = λ i. a
refl {a = a} = λ i. a
rfl = λ {{a}} i. a
rfl = λ {{a}} i. a
Runs A = (g : ℕ) → (fit : ℕ) → pick (times six (times six six)) A
same b = b
same-tree = refl
Sealed : Type 0 → Type 0
Sealed A = ℕ
sealed-head x y = zero
shallow {{T}} Q t q {{a = a}} e = record {{ tagAt = zero }}
shared p = (p 0).1
sigA v t = zero
sigA2 i Q P x y = zero
sigC v t = zero
six = suc (suc (suc (suc (suc (suc zero)))))
sixteen = dbl (dbl (dbl (dbl (suc zero))))
size : {{A : Type 0}} → A → ℕ\nsize x = zero\n
slow = refl
split i = [ i = 0 ↦ λ h F h2. zero | i = 1 ↦ λ h F h2. zero ]
split i = [ i = 0 ↦ λ x y z. y | i = 1 ↦ λ x y z. y ]
split-alike i = [ i = 0 ↦ λ y. zero | i = 1 ↦ λ y. zero ]
split-apart i = [ i = 0 ↦ λ x y. zero | i = 1 ↦ λ x y. zero ]
Sq A a b = (i : 𝕀) → Id A i [ i = 0 ↦ a | i = 1 ↦ b ]
sq {{A}} {{n}} a s = record {{ tag = zero }}
suc n + m = suc (n + m)
supplied-head P x = zero
supplied-then-exact P x y = zero
sym {{a}} p = λ i. hcom 0 1 a [ i = 0 ↦ j. p j | i = 1 ↦ j. a ]
synthesized G h = map' G h
T (suc n) = ℕ
T (suc n) X = (x : T n X) × T n (X × ℕ)
T false n = Vec Bool n
T true n = Vec ℕ n
T zero = ℕ
T zero X = X
through-an-alias p = zero
times (suc m) n = n + times m n
times zero n = zero
tip = λ T n l e. e
told T R Q a {{h = h}} e1 e2 = a
top x r = r
Tree (suc n) i y a = Tree n i y a × Tree n i y (suc a)
Tree zero i y a = ℕ
TreeOver A = (T : Type 1) → (T → T → T) → (A → T) → T
TreeOver' A = (T : Type 1) → (T → T → T) → (A → T) → T → T
twice m p = m
two = zero
two g b = zero
two-implicits x y z = zero
u = ends (λ i. zero)
u = g (cons zero nil)
uncong p q = zero
under-a-constant-λ x y = zero
under-formers k v = k
unit n = n
use crate::elab::determined::{How, Told};
use crate::elab::error::ElabErrorKind as EK;
use crate::session::{Checked, DeclReport, Status, check_file};
use-a-family B s a x = a-family s x
use-act r F x h = r.act F h
use-arrow F x h = arrow F h
use-in-a-block F x y h = in-a-block F h
use-in-the-result F x = in-the-result F
use-Loop F x h = loop
use-map' F x y h = map' F (map' F h)
use-node t x h = node t h
useBeside = beside isZero
useFun = fun
useG v = g (λ f. Vec ℕ (f (suc zero))) v
useTwo = two
useUnit = unit zero
useWrap = wrap isZero
v = line (λ i. suc zero)
v1 = cons zero nil
VN n = Vec ℕ n
VN n = Vec ℕ n
VN n = Vec ℕ n
W X = X × X
W1 C = Fun C C
W2 C = W1 C × W1 C
W3 C = W2 C × W2 C
W4 C = W3 C × W3 C
waits-twice h1 w h2 F = (h1 , h2)
wide r b = zero
Wr X = (x : X) × ℕ
Wrap X = (x : X) × ℕ
Wrap X = (x : X) × ℕ
Wrap X = (x : X) × ℕ
wrap z = zero
wrong = λ i. zero
zero + m = m
{tower}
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
«use» = sym rfl
«use» T R Q t q r e = told T R Q (ends T R Q r e) r e
ℕCat = record {{ Ob = ℕ ; Hom = λ _ _. ℕ ; id = zero }}
