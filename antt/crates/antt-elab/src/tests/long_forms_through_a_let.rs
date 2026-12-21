




























































































                        .iter()
                        .map(|e| (d.name.clone(), e.words().into_owned()))
                        d.errors.iter().map(|e| e.kind.clone()).collect(),
                        d.name.clone(),
                    (
                    )
                    d.errors
                (d.errors.first()).map(|e| (e.kind.clone(), e.message.to_string()))
                (d.errors.iter().map(|e| e.kind.clone())).collect::<Vec<_>>()
                .as_ref()
                .clone()
                .collect()
                .collect::<Vec<_>>();
                .expect("a goal's type")
                .filter(|d| !d.errors.is_empty())
                .flat_map(|d| {
                .glued
                .goal
                .map(|d| {
                assert!(c.decls.iter().any(|d| d.name == name), "{name}");
                assert!(d.errors.is_empty(), "{name}: {:?}", d.errors);
                assert!(d.errors.is_empty(), "{}: {:?}", d.name, d.errors);
                c.normal_form(name).unwrap_or_else(|_| panic!("{name}"))
                let d = c.decls.iter().find(|d| d.name == *name).expect(name);
                let d = c.decls.iter().find(|d| d.name == name).expect("declared");
                let d = c.decls.iter().find(|d| d.name == name).expect(name);
                })
                })
            !(found.as_ref()).is_some_and(|(k, said)| k == kind && said.contains(words))
            "(A : Type 0) (i : 𝕀) (u : A) → A",
            "(A : Type 0) (i : 𝕀) (u : A) → C A i",
            "(A : Type 0) (i : 𝕀) → C A i → A",
            "\nabbrev back{k} : {}\nback{k} = {}\n",
            "a `tcoe` moves an element of a data type that has indices, but this has type `A`",
            "an `fcoe` keeps the parameters of `Box` fixed, but this line is `Box (P i) (coe 0 i (j. P j) a)`, and with its parameters at `i = 0` it would be `",
            "an `fcoe` moves between the indices of a data type, and `U` has none",
            "f1", "f2", "f3", "f4", "f5", "t1", "t2", "t3", "t4", "t5", "t6", "t7", "Q", "R",
            "g : (A B : Type 0) (e : Eqv A B) (i : 𝕀) (a : A) → Box (V i A B e) (vin i a (e.0 a))
            "g : (A B : Type 0) (P : Prim.Path (Type 0) A B) (a : A) (x : Box A a) → {goal}
            "give its parameters alone; this line comes to `Box A a`",
            "it is not yet determined here whether that is where the line begins",
            "the line of an `fcoe` is a data type applied to its parameters and indices, but this is `A`",
            "the line of an `fcoe` is a data type applied to its parameters and indices, but this line is not yet determined here",
            "the line of this `tcoe` is `Box` applied to its parameters, but this line is not yet determined here",
            "what this `tcoe` moves has type `Box A a`, but the line begins at `Box B a`",
            "{COMPOSITE}
            "{COMPOSITE}
            "λ A a b p x. fcoe 0 1 (i. Box A (p i)) x",
            "λ A B e. λ (i : 𝕀). λ a. let x : V i A B e = vin i a (e.0 a) in x",
            "λ A B e. λ (i : 𝕀). λ g. vproj i (let x : V i A B e = g in x) e",
            "λ A B P a x. tcoe 0 1 (i. Box (P i)) (let x' : Box (P 0) a = x in x')",
            "λ A. λ (i : 𝕀). λ c. cap (let x : hcom 0 1 A [ i = 0 ↦ z. A | i = 1 ↦ z. A ] = c in x)",
            "λ A. λ (i : 𝕀). λ u. coe 1 0 (z. A) u",
            "λ A. λ (i : 𝕀). λ u. let x : hcom 0 1 A [ i = 0 ↦ z. A | i = 1 ↦ z. A ] = ([ i = 0 ↦ u | i = 1 ↦ u ], coe 1 0 (z. A) u) in x",
            "λ T A B e. λ (i : 𝕀). λ x'. let x'' : V i A B e = vin i x' (e.0 x') in x''",
            (c.decls.iter())
            (d.status, said)
            (errors, c.normal_form("waits").expect("waits"))
            (shown.glued.clone(), of("back").errors.len())
            .collect()
            .collect();
            .map(|(k, (signature, body))| format!("d{k} : {signature}\nd{k} = {body}\n\n"))
            .map(|name| {
            // (nothing fixes the type of the λ's variable `x`)
            ["d0", "d1", "d2"].map(|name| {
            ["g0", "g1"].map(computed),
            ["three", "apart", "plain"].map(|name| {
            [of("mk").notes.len(), of("other").notes.len()]
            assert!(c.stopped.is_none(), "{:?}", c.stopped);
            assert!(c.stopped.is_none(), "{:?}", c.stopped);
            assert!(c.stopped.is_none(), "{:?}", c.stopped);
            assert!(c.stopped.is_none(), "{:?}", c.stopped);
            assert!(c.stopped.is_none(), "{:?}", c.stopped);
            assert!(c.stopped.is_none(), "{:?}", c.stopped);
            assert!(c.stopped.is_none(), "{:?}", c.stopped);
            assert!(c.stopped.is_none(), "{:?}", c.stopped);
            assert!(c.stopped.is_none(), "{:?}", c.stopped);
            assert!(c.stopped.is_none(), "{:?}", c.stopped);
            assert!(d.errors.is_empty(), "{:?}", d.errors);
            assert!(d.errors.is_empty(), "{}: {:?}", d.name, d.errors);
            assert!(of("other").errors.is_empty(), "{:?}", of("other").errors);
            c.normal_form(&name).unwrap_or_else(|_| panic!("{name}"))
            d.errors.iter().map(|e| e.kind.clone()).collect::<Vec<_>>()
            d.errors.iter().map(|e| e.kind.clone()).collect::<Vec<_>>()
            d.notes.clone()
            EK::CannotInfer,
            EK::ExpectedDataType,
            EK::ExpectedDataType,
            EK::ExpectedDataType,
            EK::ExpectedDataType,
            EK::ExpectedDataType,
            EK::ExpectedDataType,
            EK::TypeMismatch,
            EK::TypeMismatch,
            errors.map(|e| format!("{e:?}")).collect::<Vec<_>>()
            for d in c.decls.iter().filter(|d| d.name != "boom") {
            for name in ["v1", "v2", "w1"] {
            g.goals[0]
            goal.normal.clone().unwrap_or_else(|| goal.glued.clone())
            let d = c.decls.iter().find(|d| d.name == "boom").expect("boom");
            let d = c.decls.iter().find(|d| d.name == "f").expect("f");
            let d = c.decls.iter().find(|d| d.name == "w").expect("w");
            let d = c.decls.iter().find(|d| d.name == "w2").expect("w2");
            let errors = (c.decls.iter())
            let errors = c.decls.iter().flat_map(|d| &d.errors);
            let g = c.decls.iter().find(|d| d.name == "g").expect("declared");
            let goal = of(name).goals[0].goal.as_ref().expect("a goal's type");
            let name = format!("back{k}");
            let of = |name: &str| c.decls.iter().find(|d| d.name == name).expect("declared");
            let of = |name: &str| c.decls.iter().find(|d| d.name == name).expect("declared");
            let said: Vec<String> = d.errors.iter().map(|e| e.message.to_string()).collect();
            let shown = of("g").goals[0].goal.as_ref().expect("a goal's type");
            of("back0").errors.len() + of("back1").errors.len(),
            signatures[k], shown[k]
            vec![EK::BoundaryMismatch],
            vec![EK::TypeMismatch],
            vec![EK::TypeMismatch],
            }
            }
            })
            })
            })
        "(A : Type 0) (a b : A) (p : Prim.Path A a b) → Box A a → Box A b",
        "(A B : Type 0) (P : Prim.Path (Type 0) A B) (a : A) → Box A a → Box B (coe 0 1 (i. P i) a)",
        "(A B : Type 0) (P : Prim.Path (Type 0) A B) (a : A) → Box A a → Box B (coe 0 1 (i. P i) a)",
        "abbrev C : (A : Type 0) (i : 𝕀) → Type 0
        "abbrev C : (A : Type 0) (i : 𝕀) → Type 0
        "abbrev D : (A : Type 0) (P : (z : 𝕀) → Type 0 [ z = 0 ↦ A ]) (i : 𝕀) → Type 0
        "abbrev un : (A B : Type 0) (e : Eqv A B) (i : 𝕀) → V i A B e → B
        "Box (hcom 0 1 A [ i = 0 ↦ z. A | i = 1 ↦ z. A ]) ([ i = 0 ↦ u | i = 1 ↦ u ], coe 1 0 (z. A) u)",
        "Box A (cap c)",
        "data Ph (A : Type 0) (B : Type 0) : A → Type 0 where
        "data Two (A : Type 0) (F : A → Type 0) : (a : A) → F a → Type 0 where
        "data ℕ : Type 0 where
        "f1 : U → U
        "v1 : (A B : Type 0) (e : Eqv A B) (i : 𝕀) (a : A) → V i A B e
        "w2 : (A B : Type 0) (e e' : Eqv A B) (i : 𝕀) (g : V i A B e) → Box B (vproj i (let x : V i A B e' = g in x) e')
        "{COMPOSITE}
        "{words}"
        "{}",
        "{}",
        "λ A a b p x. fcoe 0 1 (i. Box A (p i)) x".to_string(),
        "λ A B P a x. coe 0 1 (i. Box (P i) (coe 0 i (j. P j) a)) x".to_string(),
        "λ A B P a x. tcoe 0 1 (i. Box (P i)) x".to_string(),
        "λ p. λ (i : 𝕀). elim (let x : ℕ = hcom 0 1 zero [ i = 0 ↦ j. p j | i = 1 ↦ j. zero ] in x) as (λ x. ℕ) [ zero ↦ zero | suc n ↦ n ]"
        &[
        &["m", "s"],
        &format!(
        &format!(
        &format!(
        &format!(
        &format!("{TEXT}\nother : (A : Type 0) (a : A) → E A\nother A a = (a, a)\n"),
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
        (back.errors.len(), c.normal_form("back").expect("back"))
        (BOUND, "(A : Type 0) (i : 𝕀) (cap : C A i) → A"),
        (EK::ExpectedDataType, "and `U`, the type of this, has none"),
        (EK::ExpectedDataType, "has a type not yet determined here"),
        (EK::NotASignature, "`coe` is not among the forms of a face"),
        (EK::NotASignature, "`tcoe` is not among the forms of a face"),
        (EK::TypeMismatch, ""),
        (errors.map(|e| format!("{e:?}")).collect(), back)
        (names.iter())
        (TEXT, "(A : Type 0) (i : 𝕀) → C A i → A"),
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
        );
        .collect();
        .filter(|(_, (found, (kind, words)))| {
        .map(|(k, (found, _))| (k, found))
        // (the mismatch of any term that is checked)
        [
        [
        [
        [
        [
        ["mk", "un", "both"],
        ]
        ]
        ]
        ]
        ],
        ],
        again += &format!(
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        assert!(shown[0].contains("Prim.cap (let "), "{}", shown[0]);
        assert!(t.errors.is_empty(), "{:?}", t.errors);
        assert_eq!((errors, back), (Vec::new(), shown));
        assert_eq!(t.errors.len(), 1, "{:?}", t.errors);
        assert_eq!(t.errors[0].kind, EK::TypeMismatch);
        assert_eq!(t.goals.len(), 1);
        COMPOSITE,
        for d in &c.decls {
        format!("{STUCK}\nabbrev back : (p : Prim.Path ℕ zero zero) (i : 𝕀) → ℕ\nback = {shown}\n");
        goals[0], goals[1]
        let (shown, errors, back) = pasted(text, ["un"], [signature]);
        let back = c.decls.iter().find(|d| d.name == "back").expect("back");
        let back = std::array::from_fn(|k| {
        let computed = |name: &str| {
        let errors = c.decls.iter().flat_map(|d| &d.errors);
        let of = |name: &str| c.decls.iter().find(|d| d.name == name).expect("declared");
        let t = c.decls.iter().find(|d| d.name == "t").expect("t");
        let t = c.decls.iter().find(|d| d.name == "t").expect("t");
        let text: String = (SIGNATURES.iter().zip(&bodies).enumerate())
        names.map(|name| c.normal_form(name).unwrap_or_else(|_| panic!("{name}")))
        panic!("{errors:?}")
        said,
        shown,
        shown,
        shown,
        shown[0]
        shown[0].ends_with("= ([ i = 0 ↦ u ], coe 1 0 (z. P z) u) in x"),
        t.errors[0].message.to_string()
        with(&text, |c| {
        words.contains("a tuple is checked against a type not yet determined here"),
        written[..2],
        written[2]
        written[2].contains("fcoe 0 1 (") && written[2].contains("(tcoe 0 1 ("),
        |c| -> Vec<(String, Vec<EK>)> {
        |c| ["un", "gl", "gx"].map(|name| c.normal_form(name).unwrap_or_else(|_| panic!("{name}"))),
        |c| {
        |c| {
        |c| {
        |c| {
        |c| {
        |c| {
        |c| {
        |c| {
        |c| {
        |c| {
        }
        })
        })
        });
        },
        },
        },
        },
        },
        },
        },
        },
        },
        },
        },
        };
    (shown, errors, back)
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
    ]);
    ];
    ];
    ];
    ];
    assert!(
    assert!(
    assert!(
    assert!(!written.iter().any(|nf| nf.contains('⟨')), "{written:?}");
    assert!(expected.contains(composition), "{expected}");
    assert!(wrong.is_empty(), "{wrong:#?}");
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!((errors, again), (0, shown));
    assert_eq!((errors, back), (Vec::new(), shown));
    assert_eq!((errors, back), (Vec::new(), shown));
    assert_eq!((errors, back), (Vec::new(), shown));
    assert_eq!((errors, back), (Vec::new(), shown));
    assert_eq!((shown, refused), (goals.map(str::to_string), 0));
    assert_eq!((shown.as_str(), refused), (goal, 0));
    assert_eq!(errors, Vec::<String>::new());
    assert_eq!(found, (crate::session::Status::Unsolved, Vec::new()));
    assert_eq!(kinds, [EK::BoundaryMismatch]);
    assert_eq!(kinds, [EK::TypeMismatch]);
    assert_eq!(name, "never");
    assert_eq!(normal, "λ A. λ (i : 𝕀). λ u. coe 1 0 (z. A) u");
    assert_eq!(normal_forms(written.clone()), written);
    assert_eq!(notes, [0, 1]);
    assert_eq!(notes, []);
    assert_eq!(refused, []);
    assert_eq!(refused, [None, None]);
    assert_eq!(refused.len(), wanted.len());
    assert_eq!(shown, ["λ A a. let x : hcom 0 1 A [ ] = ([ ], a) in x"]);
    assert_eq!(shown, goal);
    const BOUND: &str = "abbrev C : (A : Type 0) (i : 𝕀) → Type 0
    const SIGNATURES: [&str; 3] = [
    const TEXT: &str =
    const TEXT: &str = "abbrev C : (A : Type 0) (i : 𝕀) → Type 0
    const TEXT: &str = "abbrev C : (A : Type 0) (i : 𝕀) → Type 0
    const TEXT: &str = "abbrev E : (A : Type 0) → Type 0
    for (text, signature) in texts {
    for k in 0..N {
    let (errors, again) = with(&pasted, |c| {
    let (errors, back) = with(&again, move |c| {
    let (errors, normal) = with(
    let (shown, errors, back) = pasted(
    let (shown, errors, back) = pasted(TEXT, ["mk"], ["(A : Type 0) (a : A) → E A"]);
    let (shown, errors, back) = pasted(TEXT, ["mk"], [signature]);
    let (shown, errors, back) = pasted(TEXT, ["outer"], [signature]);
    let (shown, refused) = with(
    let (shown, refused) = with(&text, |c| {
    let [(name, words)] = errors.as_slice() else {
    let composition = "let x : ?0 T a b e r = hcom 0 1 (coe 0 1 (j. ?0 T a b e r) (?1 T a b e r)) [ i = 0 ↦ j. coe j 1 (j'. ?0 T a b e r) (?1 T a b e r) | i = 1 ↦ j. coe j 1 (j'. ?0 T a b e r) (?1 T a b e r) ] in x";
    let errors = with(
    let expected = (said.split('`').nth(1)).unwrap_or_else(|| panic!("a quoted type: {said}"));
    let found = with(
    let goal = "Box (Box B (coe 0 1 (i. P i) a)) (tcoe 0 1 (i. Box (P i)) x)";
    let goal = "Box (V i A B e) (let x : V i A B e = vin i a (e.0 a) in x)";
    let goals = [
    let kinds = with(
    let kinds = with(
    let mut again = text.to_string();
    let normal_forms = |bodies: [String; 3]| {
    let notes = with(
    let notes = with(
    let pasted =
    let pasted = OPEN_TYPE.replace("AT", &format!("(let hh : {expected} = ? in hh)"));
    let refused = refusals(
    let refused = refusals(
    let refused = with(
    let said = with(
    let said = with(&OPEN_TYPE.replace("AT", "(Type 0)"), |c| {
    let shown = with(
    let shown = with(
    let shown = with(STUCK, |c| c.normal_form("t").expect("t"));
    let shown = with(text, move |c| {
    let signature = "(A : Type 0) (i j : 𝕀) (u : A) → O A i j";
    let signature = "(A : Type 0) (P : (z : 𝕀) → Type 0 [ z = 0 ↦ A ]) (i : 𝕀) (u : P 1) → D A P i";
    let src = format!("{PRE}{text}");
    let text = format!(
    let texts = [
    let wanted = [
    let written = normal_forms([
    let wrong: Vec<_> = (refused.iter().zip(wanted).enumerate())
    names: [&'static str; N],
    signatures: [&'static str; N],
    super::with_large_stack(move |_| f(&check_file(&src, antt_terms::StackBudget::UNLIMITED)))
    text: &'static str,
    with(&format!("{MOVES}{text}"), move |c| {
    with(&pasted, |c| {
    }
    }
    })
    });
    });
    });
    });
    });
    });
    };
    };
  ([ j = 0 ↦ ([ i = 0 ↦ u ], coe 1 0 (z. A) u) | i = 0 ↦ u ], coe 1 0 (z. C A i) (inner A i u))
  (r : Prim.Path (Prim.Path T b b) (coe 0 1 (j. Prim.Path T (e j) (e j)) (λ i. a)) (λ i. b))
  box : (a : A) → Box A a
  l : (x : U) (i : 𝕀) → Q x [ i = 0 ↦ coe 0 1 (z. Q x) (q x) | i = 1 ↦ q x ]
  let b : (i j : 𝕀) → K U t c i j = (λ i j. ([ i = 0 ↦ (ℕ → ℕ) | j = 0 ↦ ℕ ], coe 0 1 (z. U) t)) in
  let k : (i : 𝕀) → b i 0 = (λ i. zero) in
  let q : Eq ℕ (k 0 zero) zero = rfl in
  m : (x : U) (i : 𝕀) → R x [ i = 0 ↦ tcoe 0 1 (z. R) (r x) | i = 1 ↦ r x ]
  ph : (a : A) → Ph A B a
  q : (x : U) → Q x
  r : (x : U) → R x
  rfl : Eq A a a
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  two : (a : A) (b : F a) → Two A F a b
  u : U
  zero
  zero : ℕ
  zero : ℕ
  → (y : A) (e : Prim.Path A x y) → P y e → P y e
  → Box (V i A B e → B) (λ g. vproj i (let x : V i A B e = g in x) e)
  → Box (V i A B e) (let x : V i A B e = vin i a (e.0 a) in x)
  → Box B (coe 0 1 (i. P i) a)
  → Prim.Path (Prim.Path T b b) (coe 0 1 (j. Prim.Path T (e j) (e j)) (λ i. a)) (λ i. b)
  → Two (P 1) (F 1) (coe 0 1 (i. P i) a) (coe 0 1 (i. F i (coe 0 i (j. P j) a)) b)
"
"
"
"
",
",
",
",
",
",
",
",
",
",
";
";
";
";
";
";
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
) -> ([String; N], Vec<String>, [String; N]) {
-- a level parameter and a variable are spelled like the name that the `let` would have
// ---- `fcoe` and `tcoe` ----
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `vin` and `vproj` are printed through a typed `let` where the text does not fix their V type, and so is an `hcom`
//! where antt synthesizes a type.
/// `AT` stands where the second argument of `pj` does. While that is read, `pj`'s implicit `A` and `x` are still open, and the coercion in
/// `cap` takes an element of a subtype out of the subtype. And where the type of its argument is not yet determined, its refusal is one that
/// A composite type with no face: the first component stands in a dead position. `[ ]` is what one writes there, and other text gets a note.
/// A data type with two indices, the second's type over the first: the second lands where it is coerced along its type at the first one's
/// A metavariable in a composition's type is shown, since a message's legend may speak of it. The type then stands in a `let`, and not
/// A pair that is read in two branches, in one of which its type has no face left: the first component is elaborated in the other, so nothing
/// A pair too waits for its type: where that is not yet determined, the tuple's refusal is one that may wait, and once the rest of the call has told the
/// A side is checked against its tube at the FAR end, and coerced back along it to meet the cap: here the tube is no constant line.
/// a variable of the context. What the goals print is put in their place, and is that type.
/// An element of a composite type is written as a pair, and its cap is taken by `cap`. Each is read, printed so, and
/// antt synthesizes the type of an `elim`'s scrutinee, and only checks a composition. So a composition that is stuck there is printed with
/// As an argument the `let` stands in parentheses. What the goal prints is then put in the goal's place, and is that type.
/// comparison tells nothing; and a pair of types whose sides disagree would be a cast from `ℕ` to `ℕ → ℕ`, with which antt would compute before the
/// copies' errors, and their normal forms.
/// Each is read where it is written. `coe` at a data type with indices computes to the two. What `antt nf` prints of each of the three holds no
/// Each is read, also where no type is expected of it, and converts with the short form that one writes.
/// Each side of a pair is read under its own face alone. Here the side on `j = 0` is a pair itself, at a composite type that is gone where `i = 0`
/// filler, as the kernel has it. A subtype's element is moved as its base's.
/// here: at `0` and at `1` it is no pattern. So the declaration is withheld for the blank, and nothing else is said of it.
/// holds too: read there, it would be refused.
/// hole's type, and is read.
/// index in angle brackets, is admitted in the definition's place, and computes to the same.
/// is said of it.
/// its type, and the print is read back as the same term.
/// kernel has seen it (as `fixtures/surface/reject/cubical/SystemOfTypesBoundByLetIsNoCast.antt` does with a system).
/// may wait: the λ below is checked again once the rest of the call has told its binder's type.
/// read back as the same term. No type is expected of a normal form as a whole, so the composite type is written in a `let`.
/// The first error of each of `names`, as its kind and its words; `None` for one that is admitted.
/// The normal forms of `names` in `text`; then each is pasted as the body of a copy of its definition, whose signature is `signatures`' entry: the
/// The sides of a pair are compared where two faces hold. Here every side coerces back to the cap, since the tube's equivalence is constant, so that
/// the type that is expected of it has computed to a composition at `A`.
/// The V type that is written is held to the term's own: so the form still tells two terms apart.
/// type, and it is a composite one, the pair is read as a box. If nothing tells it, the refusal stands. And a pair is read at a subtype of a composite type.
/// variable `g` is not fixed.
/// What a definition's normal form reads. No type is expected of the whole there, so nothing gives `vin` its V type, and the type of the λ's
/// What is refused, and as what.
/// What the kernel would refuse, or its evaluator take on trust, is refused where it is written, in the author's terms.
/// Where a text has a `cap` of its own, an item or a binder, the prelude's is written `Prim.cap`, and read so.
/// where the kernel's syntax has it, which antt does not read. What the refusal expected is put in the refused term's place as a
/// Where the text fixes the composite type, nothing of it is written: a pair as an argument at a type that is written before it, and the cap of
/// Where the text of what a `tcoe` moves fixes its type, no `let` is written: a goal prints the form as one writes it.
/// While it is open whether a parameter varies, a metavariable stands for the `fcoe`, and nothing computes with it. Nothing decides the blank
abbrev boom : (U : Type 1) (t : U) (c : (b : U) → Contr₁ (Fib₁ (Type 0) U (λ x. t) b)) → ℕ
abbrev both : (A : Type 0) (i : 𝕀) (u : A) → A
abbrev cap : Type 1
abbrev Contr : (C : Type 0) → Type 0
abbrev Contr₁ : (C : Type 1) → Type 1
abbrev Eqv : (A B : Type 0) → Type 0
abbrev f : (A : Type 0) (i k : 𝕀) (u : A) → [ i = 1 ∨ k = 0 ] → C A i
abbrev Fib : (A B : Type 0) (f : A → B) (b : B) → Type 0
abbrev Fib₁ : (A C : Type 1) (f : A → C) (c : C) → Type 1
abbrev gl : (A B : Type 0) (e : Eqv A B) (i : 𝕀) (a : A) → V i A B e
abbrev gx {x} : (T : Type x) (A B : Type 0) (e : Eqv A B) (i : 𝕀) (x' : A) → V i A B e
abbrev inner : (A : Type 0) (i : 𝕀) (u : A) → C A i
abbrev K : (U : Type 1) (t : U) (c : (b : U) → Contr₁ (Fib₁ (Type 0) U (λ x. t) b)) (i j : 𝕀) → Type 1
abbrev mk : (A : Type 0) (a : A) → E A
abbrev mk : (A : Type 0) (i : 𝕀) (u : A) → C A i
abbrev mk : (A : Type 0) (P : (z : 𝕀) → Type 0 [ z = 0 ↦ A ]) (i : 𝕀) (u : P 1) → D A P i
abbrev O : (A : Type 0) (i j : 𝕀) → Type 0
abbrev outer : (A : Type 0) (i j : 𝕀) (u : A) → O A i j
abbrev Path₁ : (A : Type 1) → A → A → Type 1
abbrev pick : {T : Type 1} → T → T
abbrev pred : ℕ → ℕ
abbrev t : (p : Prim.Path ℕ zero zero) (i : 𝕀) → ℕ
abbrev un : (A : Type 0) (i : 𝕀) (cap : C A i) → A
abbrev un : (A : Type 0) (i : 𝕀) → C A i → A
abbrev un : (A : Type 0) (i : 𝕀) → C A i → A
abbrev waits : (A : Type 0) (i : 𝕀) (u : A) → A
after : {{X Y : Type 0}} → X → (X → Y) → Y
after x f = f x
apart : (A : Type 0) (i : 𝕀) (u v : A) → C A i
apart A i u v = ([ i = 0 ↦ u | i = 1 ↦ u ], v)
back : (A B : Type 0) (e : Eqv A B) (i : 𝕀) (a : A) → Box (V i A B e) (vin i a (e.0 a)) → {goal}
back A B e i a b = b
back0 : (A : Type 0) (i : 𝕀) (u : A) → Box (C A i) (mk A i u) → {}
back0 A i u b = b
back1 : (A : Type 0) (i : 𝕀) (c : C A i) → Box A (un A i c) → {}
back1 A i c b = b
boom U t c =
both A i u = un A i (mk A i u)
C A i = hcom 0 1 A [ i = 0 ↦ z. A ]
C A i = hcom 0 1 A [ i = 0 ↦ z. A ]
C A i = hcom 0 1 A [ i = 0 ↦ z. A | i = 1 ↦ z. A ]
C A i = hcom 0 1 A [ i = 0 ↦ z. A | i = 1 ↦ z. A ]
C A i = hcom 0 1 A [ i = 0 ↦ z. A | i = 1 ↦ z. A ]
C A i = hcom 0 1 A [ i = 0 ↦ z. A | i = 1 ↦ z. A ]
cap = Type 0
const COMPOSITE: &str = "abbrev C : (A : Type 0) (i : 𝕀) → Type 0
const MOVES: &str = "\
const OPEN_TYPE: &str = "pj : {A : Type 0} {x : A} (P : (y : A) → Prim.Path A x y → Type 0) → P x (λ i. x)
const PRE: &str = "\
const STUCK: &str = "data ℕ : Type 0 where
Contr C = (c : C) × ((x : C) → Prim.Path C x c)
Contr₁ C = (c : C) × ((x : C) → Path₁ C x c)
D A P i = hcom 0 1 A [ i = 0 ↦ z. P z ]
data Box (A : Type 0) : A → Type 0 where
data Eq (A : Type 0) (a : A) : A → Type 0 where
data Q : U → Type 0 where
data R : U → Type 0 where
data U : Type 0 where
E A = hcom 0 1 A [ ]
Eqv A B = (f : A → B) × ((b : B) → Contr (Fib A B f b))
f A i k u = ([ i = 0 ↦ u ], coe 1 0 (z. A) u)
f1 x = fcoe 0 1 (i. U) x
f2 : (A B : Type 0) (P : Prim.Path (Type 0) A B) (a : A) → Box A a → Box B (coe 0 1 (i. P i) a)
f2 A B P a x = fcoe 0 1 (i. Box (P i) (coe 0 i (j. P j) a)) x
f3 : (A : Type 0) → A → A
f3 A a = fcoe 0 1 (i. A) a
f4 : (A : Type 0) (a b : A) (p : Prim.Path A a b) → Box A b → Box A b
f4 A a b p x = fcoe 0 1 (i. Box A (p i)) x
f5 : (A : Type 0) (a : A) → Box A a → Box A a
f5 A a x = fcoe 0 1 (i. _) x
Fib A B f b = (a : A) × Prim.Path B (f a) b
Fib₁ A C f c = (a : A) × Path₁ C (f a) c
fn a_box_is_a_pair_and_a_cap_is_taken_by_cap() {
fn a_cap_that_is_hidden_is_written_behind_prim() {
fn a_composition_that_is_a_scrutinee_is_printed_through_a_typed_let() {
fn a_composition_whose_type_holds_a_metavariable_is_printed_through_a_typed_let() {
fn a_first_component_that_one_branch_passes_over_gets_no_note() {
fn a_formal_and_a_total_coercion_are_read_and_their_prints_are_read_back() {
fn a_formal_coercion_waits_while_a_blank_stands_among_its_parameters() {
fn a_formal_or_total_coercion_that_does_not_fit_is_refused() {
fn a_pair_waits_for_a_composite_type_and_is_read_at_a_subtype_of_one() {
fn a_side_is_read_under_its_own_face_alone() {
fn a_side_lives_at_the_far_end_of_its_tube() {
fn a_total_coercion_moves_each_index_along_its_type() {
fn a_total_coercion_of_a_variable_of_the_context_is_printed_as_one_writes_it() {
fn a_vin_that_is_an_argument_stands_in_parentheses() {
fn another_v_type_than_the_terms_is_refused() {
fn cap_sees_through_a_subtype_and_waits_for_a_type() {
fn each_is_printed_through_a_typed_let() {
fn each_is_read_back() {
fn pasted<const N: usize>(
fn refusals(text: &str, names: &'static [&'static str]) -> Vec<Option<(EK, String)>> {
fn sides_that_disagree_are_refused() {
fn what_is_no_box_and_no_cap_is_refused() {
fn where_the_text_fixes_the_composite_type_no_let_is_written() {
fn with<R: Send + 'static>(text: &str, f: impl FnOnce(&Checked) -> R + Send + 'static) -> R {
fn with_no_face_the_first_component_is_passed_over() {
g A B e i a = ?
g A B P a x = ?
g0 : (A : Type 0) (i : 𝕀) (u : A) → Box (C A i) (mk A i u)
g0 A i u = ?
g1 : (A : Type 0) (i : 𝕀) (c : C A i) → Box A (un A i c)
g1 A i c = ?
gl A B e i a = vin i a (e.0 a)
gx T A B e i x' = vin i x' (e.0 x')
inner A i u = ([ i = 0 ↦ u ], coe 1 0 (z. A) u)
K U t c i j = hcom 1 0 U [ i = 0 ↦ z. V z (Type 0) U (λ x. t , c) | j = 0 ↦ z. V z (Type 0) U (λ x. t , c) ]
later : {{X Y : Type 0}} → (X → Y) → X → Y
later f x = f x
m : (P : Prim.Path (Type 0) U U) (F : (i : 𝕀) → P i → Type 0) (a : P 0) (b : F 0 a) → Two (P 0) (F 0) a b
m P F a b x = tcoe 0 1 (i. Two (P i) (F i)) x
mk A a = ([ ], a)
mk A i u = ([ i = 0 ↦ u | i = 1 ↦ u ], coe 1 0 (z. A) u)
mk A P i u = ([ i = 0 ↦ u ], coe 1 0 (z. P z) u)
never : (A : Type 0) (i : 𝕀) (u : A) → A
never A i u = after ([ i = 0 ↦ u | i = 1 ↦ u ], coe 1 0 (z. A) u) (λ c. cap c)
O A i j = hcom 0 1 (C A i) [ j = 0 ↦ z. C A i | i = 0 ↦ z. A ]
outer A i j u =
Path₁ A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]
pick x = x
pj P d y e r = r
plain : (A : Type 0) (u : A) → A
plain A u = cap u
pred (suc n) = n
pred zero = zero
s : (A B : Type 0) (P : Prim.Path (Type 0) A B) (a : A) (y : Box A a) (x : Box A a [ 0 = 0 ↦ y ])
s A B P a y x = tcoe 0 1 (i. Box (P i)) x
same : {T : Type 0} → T → T
same x = x
sub : (A : Type 0) (i : 𝕀) (c : C A i) (d : C A i [ i = 0 ↦ c ]) → A
sub : (A : Type 0) (i : 𝕀) (u : A) → C A i [ i = 0 ↦ mk A i u ]
sub A i c d = cap d
sub A i u = ([ i = 0 ↦ u | i = 1 ↦ u ], coe 1 0 (z. A) u)
t : (T : Type 0) (a b : T) (e : Prim.Path T a b)
t p i = pred (hcom 0 1 zero [ i = 0 ↦ j. p j | i = 1 ↦ j. zero ])
t T a b e r = pj (λ b e. Prim.Path (Prim.Path _ b b) (coe 0 1 (j. Prim.Path _ (e j) (e j)) (λ i. e 0)) (λ i. b)) AT b e r
t1 : (A : Type 0) (a : A) → A
t1 A a = tcoe 0 1 (i. Box A) a
t2 : U → U
t2 x = tcoe 0 1 (i. U) x
t3 : (A : Type 0) (a : A) → Box A a → Box A a
t3 A a x = tcoe 0 1 (i. Box A a) x
t4 : (A B : Type 0) (a : A) → Box A a → U
t4 A B a x = tcoe 0 1 (i. Box B) x
t5 : (A : Type 0) (a : A) → Box A a
t5 A a = tcoe 0 1 (i. Box A) (same _)
t6 : (A : Type 0) (a : A) → Box A a → Box A a
t6 A a x = tcoe 0 1 (i. Box _) x
t7 : (A : Type 0) (a : A) → Box A a → Box A a
t7 A a x = tcoe 0 1 (i. pick _) x
three : (A : Type 0) (i : 𝕀) (u : A) → C A i
three A i u = (u, u, u)
un A B e i g = vproj i g e
un A i c = cap c
un A i c = Prim.cap c
un A i cap = Prim.cap cap
use crate::elab::error::ElabErrorKind as EK;
use crate::session::{Checked, check_file};
v1 A B e i a = same (let x : V i A B e = vin i a (e.0 a) in x)
v2 : (A B : Type 0) (e : Eqv A B) (i : 𝕀) (a : A) → Box (V i A B e) (vin i a (e.0 a))
v2 A B e i a b = b
w : (A B : Type 0) (a b : A) (p : Prim.Path A a b) → Ph A B a → Ph A B b
w A B a b p x = fcoe 0 1 (i. Ph A _ (p i)) x
w1 : (A B : Type 0) (e : Eqv A B) (i : 𝕀) → Box (V i A B e → B) (λ g. vproj i g e)
w1 A B e i b = b
w2 A B e e' i g = ?
waits : (A : Type 0) (i : 𝕀) (c : C A i) → A
waits A i c = later (λ d. cap d) c
waits A i u = after ([ i = 0 ↦ u | i = 1 ↦ u ], coe 1 0 (z. A) u) (λ (c : C A i). cap c)
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
