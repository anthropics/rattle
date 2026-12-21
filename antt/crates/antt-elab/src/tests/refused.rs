














































































                 (to paste this, add: from {module} use one)"
                "where one has `1` (expected) and the other has `one` (found): the comparison waits for `{whole}`, which does not unfold here\n\
                &mut MemoryModules(files.into_iter().map(|(n, t)| (n.to_string(), t)).collect());
                ("A.C", format!("pub {NAT}pub one : ℕ\none = suc zero\n")),
                ("lib.Th", "pub from A.C use ℕ\n".to_string()),
                .each_ref()
                .map(|(is, half)| format!("{is}: {}", &*half.print()));
            "(m : ℕ) (v : T (odd m b))",
            "(m : ℕ) (v : T (odd m b))",
            "idl {{ℓ}} : {{A : Type ℓ}} → A → A
            "k : (b : Bool) → ({binders} → Two (Row b big) (Box n)) → {binders} → Two (Row b big) (Box (suc n))
            "k : (b : Bool) → ({binders} → Two (Row b big) (Box {n})) → {binders} → Two (Row b big) (Box (suc {n}))
            "m",
            "one has `suc (idl {A = ℕ} n)` (expected) and the other has `idl {A = ℕ} n` (found)";
            "where one has `1` (expected) and the other has `one` (found): the comparison waits for `one`, which does not unfold here"
            "where, beneath `(f : (m : ℕ) → Box m) (u : Bool) (n : ℕ)`, one has `suc n` (expected) and the other has `n` (found)"
            "where, beneath `(m : M) (n : ℕ)`, one has `suc n` (expected) and the other has `n` (found)"
            "where, beneath `(n : ℕ)`, one has `Box n` (expected) and the other has `Two M (Box n)` (found)"
            "where, beneath `{beneath}`, one has `suc {n}` (expected) and the other has `{n}` (found)"
            "{header}from {module} use ℕ, zero, suc\n\n{rest}s : (b : Bool) → Two (Row b big) (Box {whole}) → Two (Row b big) (Box (suc zero))\ns b x = x\n"
            ))
            ["expected: 1".to_string(), "found: one".to_string()],
            ];
            _ => None,
            _ => None,
            _ => None,
            _ => None,
            check_with(&src, "lib.App", modules, CheckOptions::on(stack))
            crate::elab::error::Related::NotInScope { name } => Some(&**name),
            crate::elab::error::Related::RefusedAt { beneath, .. } => Some(beneath.clone()),
            crate::elab::error::Related::RefusedAt { beneath, .. } => Some(beneath.clone()),
            crate::elab::error::Related::RefusedAt { waits_for, .. } => Some(waits_for.clone()),
            let files = [
            let halves = sides
            let modules =
            let sides = sides.as_ref().expect("a pair that can be read");
            points(&mismatch(&c, "s")),
            sides, waits_for, ..
            Some(&*format!(
            Some((halves, waits_for.clone()))
            Some(format!("where, beneath `{typed}`, {pair}")),
            Some(format!("where, beneath the binders `{names}`, {pair}")),
            Some(names.to_string()),
            Some(typed.to_string())
            vec!["one".to_string()]
         abbrev up : ℕ → ℕ → ℕ\nup zero k = k\nup (suc n) k = suc (up n k)\n\nt : (k : ℕ) → Path ℕ (up 900 k) (up 900 (suc k))\nt k = refl\n"
         t : Path (ℕ → ℕ) (λ a. plus 1 a) (λ a. a)\nt = refl {A = ℕ → ℕ} {a = λ z. plus 1 z}\n",
        "abbrev Dbl : ℕ → Type 0
        "abbrev double : ℕ → ℕ
        "abbrev double : ℕ → ℕ
        "abbrev G : ℕ → Type 0
        "abbrev Nest : ℕ → Type 0 → Type 0
        "abbrev refl {ℓ} : {A : Type ℓ} {a : A} → Path A a a
        "abbrev refl {ℓ} : {A : Type ℓ} {a : A} → Path A a a\nrefl {a = a} = λ _. a\n\n\
        "abbrev W : {M : Type 0} → M → Bool → Type 0
        "abbrev Waits : Bool → ℕ → Type 0
        "At : 𝕀 → ℕ → Type 0
        "data List : Type 0 where
        "data Other (A B : Type 0) : Type 0 where
        "f : (b : Bool) → Two (Row b big) (Box zero) → Two (Row b big) (Box (suc zero))
        "h : (b : Bool) (p q : ℕ) → (ℕ → Two (Row b big) (Box p)) → ℕ → Two (Row b big) (Box q)
        "infixl 6 ◌+◌
        "k : (b : Bool) → ((f : (m : ℕ) → Box m) (u : Bool) (n : ℕ) → Two (Row b big) (Box n)) → (f : (m : ℕ) → Box m) (u : Bool) (n : ℕ) → Two (Row b big) (Box (suc n))
        "k : (b : Bool) → ((n : ℕ) (v : Box n) → Two (Row b big) (Box n)) → (n : ℕ) (v : Box n) → Two (Row b big) (Box (suc n))
        "k : (b : Bool) → ((w : {longer}) (n : ℕ) → Two (Row b big) (Box n)) → (w : {longer}) (n : ℕ) → Two (Row b big) (Box (suc n))
        "k : (b : Bool) → ((w : {long}) (n : ℕ) → Two (Row b big) (Box n)) → (w : {long}) (n : ℕ) → Two (Row b big) (Box (suc n))
        "k : (b : Bool) → (Bool → (n : ℕ) → Two (Row b big) (Box n)) → Bool → (n : ℕ) → Two (Row b big) (Box (suc n))
        "k : {M : Type 0} (b : Bool) → ((m : M) (n : ℕ) → Two (Row b big) (Box n)) → (m : M) (n : ℕ) → Two (Row b big) (Box (suc n))
        "mod _ (f : ℕ → ℕ) (w : Box zero) where
        "o : (b : Bool) → Two (Row b big) (Box zero) → Two ℕ (Two (Row b big) (Box (suc zero)))
        "one : ℕ
        "one : ℕ
        "p : Box zero → Box (suc zero)
        "q : (b : Bool) (p : ℕ → ℕ × ℕ) → Two (Row b big) (Box (p (plus zero zero)).0) → Two (Row b big) (Box (p zero).1)
        "{PRE}abbrev refl {{ℓ}} : {{A : Type ℓ}} {{a : A}} → Path A a a\nrefl {{a = a}} = λ _. a\n\n\
        "{said:?}"
        "{said}"
        "{said}"
        "{said}"
        "{said}"
        "{said}"
        "{said}"
        (
        (
        (
        ("(m : ℕ) (v : Row b m)", "m", "(m : ℕ) (v : Row b m)"),
        ("(max_len : ℕ)", "max_len", "(max_len : ℕ)"),
        ("(«in» : ℕ)", "«in»", "(«in» : ℕ)"),
        ("(«use» : ℕ)", "«use»", "(«use» : ℕ)"),
        (c, crate::session::NORMAL_FORMS_BEGUN.get())
        (d.errors.iter().flat_map(|e| &e.related)).find_map(|r| match r {
        (points(&mismatch(c, "k")).map(str::to_string), data)
        )
        )
        )
        )
        )
        )
        )
        ))
        ));
        ));
        ),
        );
        );
        );
        .collect();
        .collect();
        .filter_map(|r| match r {
        .map(|t| (t["text"].as_str().expect("text"), t["beneath"].as_str()))
        // (and as data)
        _ => None,
        _ => None,
        _ => None,
        assert!(said.contains(halves), "{:?}", points(&said));
        assert!(tried(name), "{}", mismatch(&c, name));
        assert_eq!(
        assert_eq!(points(&mismatch(&c, "k")), Some(&*said), "{binders}");
        assert_eq!(waits_for, Some(vec![whole]));
        check_with(&src, "lib.App", modules, CheckOptions::on(stack))
        check_with(&src, "lib.App", modules, CheckOptions::on(stack))
        clause.split("; ").next()
        crate::elab::error::Related::RefusedAt {
        crate::elab::error::Related::RefusedAt { beneath, .. } => Some(&**beneath),
        crate::elab::error::Related::RefusedAt { beneath, .. } => Some(&**beneath),
        d.unfolding_help.is_some()
        format!(
        found,
        k("(n : ℕ) (v : U n)")
        k("(v : Dbl big) (n : ℕ)")
        let below = "from A.M use S\n\nabbrev pub W3 : Type 0\nW3 = S\n";
        let c = antt_terms::with_large_stack(move |stack| {
        let c = check(&format!(
        let c = check(&format!(
        let c = check_with(&src, "lib.App", modules, CheckOptions::on(stack));
        let d = c.decls.iter().find(|d| d.name == "k").expect("k");
        let d = c.decls.iter().find(|d| d.name == "k").expect("k");
        let d = c.decls.iter().find(|d| d.name == "s").expect("s");
        let d = c.decls.iter().find(|d| d.name == name).expect("reported");
        let data = (d.errors.iter().flat_map(|e| &e.related)).find_map(|r| match r {
        let files = [("A.M", m), ("A.M.C", below)].map(|(n, t)| (n.to_string(), t.to_string()));
        let halves =
        let m = "pub mod C\n\ndata S : Type 0 where\n  s0 : S\n";
        let modules = &mut MemoryModules(Default::default());
        let modules = &mut MemoryModules(Default::default());
        let modules = &mut MemoryModules(files.into_iter().collect());
        let said = format!(
        let said = mismatch(&c, "k");
        let src = format!(
        let waits_for = (d.errors.iter().flat_map(|e| &e.related)).find_map(|r| match r {
        let whole = format!("{module}.one");
        points(&mismatch(&c, "a")),
        points(&mismatch(&c, "h")),
        points(&mismatch(&c, "k")),
        points(&mismatch(&c, "k")),
        points(&mismatch(&c, "k")),
        points(&mismatch(&c, "k")),
        points(&mismatch(&c, "q")),
        points(&mismatch(&c, "s")),
        points(&mismatch(&c, "w")),
        points(&said),
        points(&said),
        points(&said),
        said.contains("bytes of the two types are identical"),
        said.contains("differ only where one has `1` (expected) and the other has `0` (found)"),
        said.contains("waits for `shut`") && tried("waits"),
        said[..2].iter().all(|(_, beneath)| beneath.is_none()),
        Some(
        Some(
        Some(
        Some(
        Some("at a computation that waits for `shut`, which does not unfold here")
        Some("where one has `(p 0).1` (expected) and the other has `(p (plus 0 0)).0` (found)")
        Some("where one has `1` (expected) and the other has `0` (found)")
        Some("where one has `1` (expected) and the other has `0` (found)"),
        Some("where one has `1` (expected) and the other has `0` (found)"),
        Some("where one has `p` (expected) and the other has `q` (found)")
        Some("where one has `q (f n)` (expected) and the other has `p (f n)` (found)"),
        Some("where, beneath `(n : ℕ)`, one has `suc n` (expected) and the other has `n` (found)")
        Some((
        Some(clause)
        told(&c),
        }
        } => {
        })
        })
        });
        });
        });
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
    );
    );
    );
    );
    );
    // (and as data)
    // (In `G i m`'s record type the label `i` hides the dimension, and the type mentions `m`, which stands after it. The field's binder gives way, and that can be pasted.)
    // (nor where a shut type may have one element, or a blank was solved beneath a shut call)
    // (not where the ends differ in a binder's name, which the print shows)
    // (so too where it hides a term)
    // a lifted name: what `unfold … in` makes
    // a long type
    // a mark: `W3` is a public abbrev of `S`, which is private to another module. (The road that this text takes is a gap, and not the rule: the abbrev
    // a type past the cap at which a print is cut
    // a type that antt does not write out
    // no name
    // stands in a module below `S`'s, and a private type of a module above is not looked at yet. When that is cured this
    // text is refused, and this part wants another road or goes.)
    // The pair is printed beside it as it is beside a short type. Where a SIDE is cut, both sides are written with nothing left out; that a binder's
    // type is cut is no ground for that: `idl {A = ℕ} n` in both, not `idl {0} {A = ℕ} n` in the second.
    ] {
    antt_terms::with_large_stack(move |stack| {
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(!said.contains("unfolding") && !tried("apart"), "{said}");
    assert!(!said.contains(SILENT) && points(&said).is_none(), "{said}");
    assert!(c.stopped.is_none(), "{:?}", c.stopped);
    assert!(mismatch(&c, "t").contains("(λ z. suc z) (λ z. suc z)`"));
    assert!(said.contains(pair), "{said}");
    assert!(said.contains(SILENT), "{said}");
    assert!(said.contains(SILENT), "{said}");
    assert!(said.contains(SILENT), "{said}");
    assert!(said.contains(SILENT), "{said}");
    assert!(said.contains(SILENT), "{said}");
    assert!(said.contains(SILENT), "{said}");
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
    assert_eq!(begun, 1);
    assert_eq!(beneath, Some("(n : ℕ)"));
    assert_eq!(beneath, Some("m n"));
    assert_eq!(beneath_of(&c), Some(format!("(w : {long}) (n : ℕ)")));
    assert_eq!(beneath_of(&c).as_deref(), Some("(_ : Bool) (n : ℕ)"));
    assert_eq!(beneath_of(&c).as_deref(), Some("w n"));
    assert_eq!(listed, ["M"]);
    assert_eq!(points(&mismatch(&c, "k")), Some(&*said));
    assert_eq!(points(&mismatch(&c, "k")), Some(&*said));
    assert_eq!(points(&mismatch(&c, "k")), Some(&*said));
    assert_eq!(points(&said), None, "{said}");
    assert_eq!(points(&said), None, "{said}");
    assert_eq!(points(&said), None, "{said}");
    assert_eq!(points(&said), None, "{said}");
    assert_eq!(points(&said), Some(pair), "{said}");
    assert_eq!(said.len(), 4, "{said:?}");
    assert_eq!(said[2..], [("suc n", beneath), ("n", beneath)], "{said:?}");
    assert_eq!(told(&c), alone("n v"));
    assert_eq!(told(&c), alone("n v"));
    assert_eq!(told(&c), alone("v n"));
    assert_eq!(told(&c).1.as_deref(), Some(typed));
    const NAT: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n";
    crate::report::beneath_json(&mut o, &e.message, &e.related);
    crate::report::terms_json(&mut o, &e.message);
    e.message.to_string()
    for (binders, n, beneath) in [
    for (header, module) in [("use lib.Th as A\n", "package.A.C"), ("", "A.C")] {
    for name in ["by-eta", "solved"] {
    for w in ["ℕ", &*longer] {
    if at == 0 {
    let (c, begun) = antt_terms::with_large_stack(move |stack| {
    let alone = |names: &str| {
    let at = said.find(POINTS)?;
    let beneath = (d.errors.iter().flat_map(|e| &e.related)).find_map(|r| match r {
    let beneath = (d.errors.iter().flat_map(|e| &e.related)).find_map(|r| match r {
    let beneath = Some("(n : ℕ) (v : Box n)");
    let beneath_of = |c: &Checked| {
    let c = antt_terms::with_large_stack(move |stack| {
    let c = check(
    let c = check(
    let c = check(
    let c = check(
    let c = check(
    let c = check(
    let c = check(
    let c = check(
    let c = check(
    let c = check(
    let c = check(
    let c = check(
    let c = check(
    let c = check(
    let c = check(
    let c = check(
    let c = check(
    let c = check(
    let c = check(
    let c = check(
    let c = check(
    let c = check(
    let c = check(
    let c = check(&format!(
    let c = check(&format!(
    let c = check(&format!(
    let c = check(&format!(
    let clause = &said[at + POINTS.len()..];
    let d = c.decls.iter().find(|d| d.name == "k").expect("k");
    let d = c.decls.iter().find(|d| d.name == "k").expect("k");
    let d = c.decls.iter().find(|d| d.name == "k").expect("k");
    let d = c.decls.iter().find(|d| d.name == "k").expect("k");
    let d = c.decls.iter().find(|d| d.name == "s").expect("s");
    let d = c.decls.iter().find(|d| d.name == name).expect(name);
    let e = (d.errors.iter().find(|e| e.kind == EK::TypeMismatch)).expect("a mismatch");
    let e = (d.errors.iter().find(|e| e.kind == EK::TypeMismatch)).expect("a mismatch");
    let e = (d.errors.iter().find(|e| e.kind == EK::TypeMismatch)).expect("a mismatch");
    let found = e.related.iter().find_map(|r| match r {
    let k = |binders: &str| {
    let listed: Vec<&str> = (d.errors.iter().flat_map(|e| &e.related))
    let long = format!("{}Two ℕ ℕ{}", "Two ℕ (".repeat(59), ")".repeat(59));
    let longer = format!("{}Two ℕ ℕ{}", "Two ℕ (".repeat(599), ")".repeat(599));
    let mut o = serde_json::json!({});
    let pair = "one has `suc n` (expected) and the other has `n` (found)";
    let pair = "one has `suc n` (expected) and the other has `n` (found)";
    let pair = "where one has `1` (expected) and the other has `0` (found)";
    let pair = "where one has `suc k` (expected) and the other has `k` (found)";
    let rest = PRE.strip_prefix(NAT).expect("it begins so");
    let said = format!("where, beneath `(_ : Bool) (n : ℕ)`, {pair}");
    let said = format!("where, beneath the binders `w n`, {pair}");
    let said = format!("where, beneath the binders `w n`, {pair}");
    let said = mismatch(&c, "apart");
    let said = mismatch(&c, "e");
    let said = mismatch(&c, "f");
    let said = mismatch(&c, "f");
    let said = mismatch(&c, "i");
    let said = mismatch(&c, "m");
    let said = mismatch(&c, "o");
    let said = mismatch(&c, "p");
    let said = mismatch(&c, "r");
    let said = mismatch(&c, "t");
    let said = mismatch(&c, "t");
    let said = mismatch(&c, "waits");
    let said: Vec<(&str, Option<&str>)> = (o["terms"].as_array().expect("terms").iter())
    let src = format!(
    let src = format!("from A.M.C use W3\n\n{PRE}{}", k("(n : ℕ) (v : W3)"));
    let src = format!("{PRE}{text}");
    let told = |c: &Checked| {
    let tried = |name| {
    let typed = "(r : record {i as i' : ℕ; y : At i m}) (n : ℕ)";
    let typed = "(r : record {x as x' : ℕ; y : Box x}) (n : ℕ)";
    }
    }
    }
    }
    }
    } else {
    })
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
  abbrev wrap : ℕ → ℕ
  box : (n : ℕ) → Box n
  boxL : (l : List) → BoxL l
  cons : ℕ → List → List
  counted : (n : ℕ) → Counted n
  false true : Bool
  lem : (b : Bool) (p : ℕ → ℕ) (n : ℕ) → Two (Row b big) (Box (p (wrap n))) → Two (Row b big) (Box (p (wrap n)))
  lem b p n x = x
  nil : List
  other : A → B → Other A B
  suc : ℕ → ℕ
  two : A → B → Two A B
  wrap n = f n
  zero : ℕ
  → Two (Row b big) (BoxL (app (map f xs) (map f ys)))
  → Two (Row b big) (Two (Box (K (plus n n) zero)) (Box (suc zero)))
"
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
",
",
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
-- (`none n` gives each row a call of its own: with `zero` the rows would share their sums)
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! (`crate::elab::refused`).
//! A type mismatch whose two types cannot be shown computed points at the place where conversion found them different
/// `Row b big` takes more steps to compute than a display has, so a type that holds it has no computed form to show.
/// `use` line that the term beside it supposes. (Under `use lib.Th as A` a text reads `A.C.one` through the qualifier.)
/// A binder's type that begins with a bracket is written whole like any other: the binders do not fall back to their names alone. A binder that the
/// A binder's type that shows a variable which the clause passes over cannot be pasted at the refusal's place. The data then has the binders' names alone, which a `λ` takes;
/// A definition of another module that no line brings is named whole; behind `package.` where something nearer than the libraries is spelled like the first segment, as on the
/// A half that cites a block's `abbrev` by its twin is shown like any other. No text can name a twin, but none has to: a refusal outside
/// A mismatch whose computed forms are shown is run once, and says what it said.
/// A name that is a reserved word is escaped, as a text writes it, and one that stands escaped already is not escaped twice.
/// A type is spelled as the sentence spells a term: a call of an abbrev that is stuck is shown as that call, not as the raw eliminator that it computes to.
/// A type that cannot be pasted is not given as if it could: the binders are then their names alone, in the sentence and in the data. Such is a type that
/// A variable that only the pair shows, and that the clause passes over, is listed as not in scope. A binder that the pair stands beneath is not.
/// An argument that a definition drops is compared in an optimistic attempt, which is no necessary part of the comparison. What differs there is
/// first differ in a case, `zero` against `n`, which no author wrote. Nothing of it is shown. What such a computation waits for is said, if
/// holds a mark, for a name that the place cannot write or on a name that a nearer one hides, one that names a definition which antt lifted out and no
/// last that the handler was consulted on.
/// Long types that have no normal form within the display's steps, but can be shown computed: the pair is found in what is shown.
/// names alone, which a `λ` takes too, and the data has the types. Where a type is cut, both have the names alone.
/// nothing to do with the two types; conversion reads more than them, so the test is not finer.
/// Of two types of paths the ends are compared, so a refused `refl` is pointed at too. Where nothing on the way waits for a definition, no `unfolding` line is advised or tried; where something does, it is.
/// pair is not there to be told.)
/// passed over, also two eliminations that wait.
/// shows such a binder, which the refusal's place does not bind, the sentence says beneath what the two stand.
/// text can name, and one that antt does not write out. (No text here reaches the marks `x@1` and `_@0`.)
/// that is a definition.
/// The binders go out with the two halves among the report's terms, so that a program can paste `λ (n : ℕ) (v : Box n). suc n` at the refusal's place,
/// the block prints the `abbrev`'s body in its place.
/// The clause that points, from [`POINTS`] on, if the message has one. Beside long types it leads.
/// The other silent clause: the two computed texts agree for as many bytes as are printed. (They differ in two pairs, so the one
/// The same goes out as data.
/// The same where the first difference in that code can be read, and would be shown: two motives, `ℕ → ℕ` and `List`.
/// The second side of a refused `refl` is put together from the first, and two sides that are cut are printed again without being computed again.
/// the sentence keeps the type, which tells its reader what the binder is.
/// The three ways in which the binders are written otherwise than by name and type. None of them arises in `lib` or the ports, so only these texts hold
/// The two types differ in one number, beside a part that cannot be computed. The pair is shown, the right way round.
/// The words of `name`'s type mismatch.
/// them. A binder that has no name and that nothing shows is written `_`. Where the types take more than the sentence has room for, the sentence has the
/// Two functions that wait on one variable are compared by the code that they were compiled to: parameters, motives and cases. The two
/// Two projections differ on sight, after the arguments before them were staged, and those hold. So the judgment that does not hold is not the
/// types name keeps that name though neither half shows it.
/// Under a binder that conversion went under, and with the clause's own names for the variables of the context, not the signature's. Where a half
/// What a side waits for is named, as the reader writes it.
/// What stands beneath must itself be fit to paste, as the two halves are.
/// where `suc n` names nothing. A later binder's type is printed beneath the earlier ones. The refusal's two types stand beneath nothing.
/// Where the two types differ at their heads, the pair would be the two types over again.
/// While anything of the declaration is open, "different" may only mean "not yet known": nothing is said. Here it is a hole that has
a : (b : Bool) (n : ℕ) → Two (Row b big) (Two (Box (K (double n) zero)) (Box zero))
a b n x = x
abbrev app : List → List → List
abbrev big : ℕ
abbrev Both : ℕ → Bool → ℕ → Type 0
abbrev deep : ℕ
abbrev G : 𝕀 → ℕ → Type 0
abbrev K : ℕ → ℕ → ℕ
abbrev map : (ℕ → ℕ) → List → List
abbrev none : ℕ → ℕ
abbrev odd : ℕ → Bool → Bool
abbrev plus : ℕ → ℕ → ℕ
abbrev Row : Bool → ℕ → Type 0
abbrev T : Bool → Type 0
abbrev ten : ℕ → ℕ
abbrev times : ℕ → ℕ → ℕ
abbrev U : ℕ → Type 0
apart : (b : Bool) (m : ℕ) → Path (Type 0) (Both 0 b m) (Both 1 b m)
apart b m = refl
app (cons x xs) ys = cons x (app xs ys)
app nil ys = ys
At j m = ℕ
big = times (ten zero) (ten zero)
both : (b : Bool) {n : ℕ} → Box (three n) → Path (Type 0) (Two (Row b big) (Two (Box (three 5)) (Box n))) (Two (Row b big) (Two (Box (three 5)) (Box 1))) → ℕ
both b x e = zero
Both n b m = Two (Box n) (Two (Row b big) (Box (shut m)))
by-eta : (b : Bool) (P : One → Type 0) (x y : One) → Path (Type 0) (Two (P x) (Two One (Row b big))) (Two (P y) (Two One (Row b big)))
by-eta b P x y = refl
const POINTS: &str = "compared part by part, the two types first differ ";
const PRE: &str = "\
const SILENT: &str = "what the two types compute to is not shown";
data Bool : Type 0 where
data Box : ℕ → Type 0 where
data BoxL : List → Type 0 where
data Counted : ℕ → Type 0 where
data Two (A B : Type 0) : Type 0 where
data ℕ : Type 0 where
Dbl (suc n) = Dbl n × Dbl n
Dbl zero = ℕ
deep = times (ten (ten zero)) (ten (ten (ten zero)))
double (suc n) = suc (suc (double n))
double (suc n) = suc (suc (double n))
double zero = zero
double zero = zero
e : (b : Bool) (n : ℕ) → Two (Row b big) (Box (double n)) → Two (Row b big) (Box (plus n n))
e b n x = x
f : (b : Bool) → Two (Waits b big) (Box zero) → Two (Waits b big) (Box (suc zero))
f b x = x
f b x = x
fn a_binders_type_that_shows_a_variable_which_the_clause_passes_over_is_left_out_of_the_data() {
fn a_definition_that_a_side_waits_for_is_named() {
fn a_definition_that_a_side_waits_for_is_named_behind_package_where_its_first_segment_is_hidden() {
fn a_mismatch_that_shows_what_its_types_compute_to_is_left_alone() {
fn a_motive_is_not_shown() {
fn a_pair_that_cites_a_twin_is_shown() {
fn a_refusal_that_was_met_after_other_judgments_were_staged_is_found() {
fn a_refused_refl_is_pointed_at_by_its_ends() {
fn a_type_that_cannot_be_pasted_leaves_the_names_alone() {
fn a_variable_that_only_the_pair_shows_is_listed_as_not_in_scope() {
fn check(text: &str) -> Checked {
fn mismatch(c: &Checked, name: &str) -> String {
fn nothing_is_said_while_something_is_open() {
fn points(said: &str) -> Option<&str> {
fn the_binders_are_spelled_as_a_text_spells_them() {
fn the_binders_are_written_as_a_lambda_takes_them() {
fn the_binders_where_a_name_or_a_type_is_wanting() {
fn the_code_of_two_eliminations_that_wait_is_not_shown() {
fn the_normal_forms_of_a_refused_refl_take_one_task() {
fn the_pair_at_which_conversion_refused_is_shown() {
fn the_pair_is_told_of_long_types_that_are_shown_with_no_normal_form() {
fn the_pair_is_under_related_too() {
fn the_terms_of_the_pair_say_beneath_which_binders_they_stand() {
fn the_two_types_are_not_shown_again() {
fn two_computed_texts_that_agree_as_far_as_they_are_printed_get_the_clause() {
fn variables_have_the_names_that_the_refusal_gives_them() {
fn what_differs_in_an_attempt_is_passed_over() {
G j m = record { i : ℕ ; y : At j m }
G n = record { x : ℕ ; y : Box n }
h b q p x = x
i : Nest deep (Two (Box zero) (Box zero)) → Nest deep (Two (Box (suc zero)) (Box (suc (suc zero))))
i x = x
idl a = a
k : (b : Bool) → ((n : ℕ) → Two (Row b big) (Box n)) → (n : ℕ) → Two (Row b big) (Box (suc n))
k : (b : Bool) → ((w : {w}) (n : ℕ) → Two (Row b big) (Box (idl n))) → (w : {w}) (n : ℕ) → Two (Row b big) (Box (suc (idl n)))
k : (i : 𝕀) (m : ℕ) → ((r : G i m) (n : ℕ) → Two (Row true big) (Box n)) → (r : G i m) (n : ℕ) → Two (Row true big) (Box (suc n))
k : (x : ℕ) → ((r : G x) (n : ℕ) → Two (Row true big) (Box n)) → (r : G x) (n : ℕ) → Two (Row true big) (Box (suc n))
k : {M : Type 0} (m : M) (b : Bool) → W m b → (n : ℕ) → Two (Row b big) (Box n)
k b x = x
k b x = x
k b x = x
k b x = x
k b x = x
k b x = x
k b x = x
k b x = x
k b x = x
k b x = x
K dropped kept = kept
k i m y = y
k m b x = x
k x y = y
m : (b : Bool) (f : ℕ → ℕ) (xs ys : List) → Two (Row b big) (BoxL (map f (app xs ys)))
m b f xs ys x = x
map f (cons x xs) = cons (f x) (map f xs)
map f nil = nil
Nest (suc n) X = Two ℕ (Nest n X)
Nest zero X = X
none n = zero
o b x = two ? x
odd (suc n) false = odd n true
odd (suc n) true = odd n false
odd zero b = b
One : Type 0
one = suc zero
one = suc zero
One = Unit {0}
p x = x
plus (suc j) k = suc (plus j k)
plus zero k = k
q b p x = x
r : (b : Bool) → Two (Row b big) ℕ → Other (Row b big) ℕ
r b x = x
refl {a = a} = λ _. a
Row b (suc n) = T (odd (times (suc n) (ten (ten (none n)))) b) × Counted (times (suc n) (ten (ten (none n)))) × Row b n
Row b zero = ⊥
s : (b : Bool) → Two (Row b big) (Box one) → Two (Row b big) (Box (suc zero))
s : (b : Bool) → Two (Row b big) (Box one) → Two (Row b big) (Box (suc zero))
s b x = x
s b x = x
shut : ℕ
shut : ℕ → ℕ
shut = zero
shut n = n
solved : (b : Bool) → Box (three 0) → ℕ
solved b x = both b x refl
suc m + n = suc (m + n)
t : (f : ℕ → ℕ) (w : Box zero) (b : Bool) (p q : ℕ → ℕ) (n : ℕ) → Two (Row b big) (Box (p (f n))) → Two (Row b big) (Box (q (f n)))
t f w b p q n x = lem f w b p n x
T false = ⊥
T true = Unit {0}
ten n = suc (suc (suc (suc (suc (suc (suc (suc (suc (suc n)))))))))
three : ℕ → ℕ
three n = 3
times (suc n) m = plus m (times n m)
times zero m = zero
U m = unfold ◌+◌ in Box (m + zero)
use crate::elab::error::ElabErrorKind as EK;
use crate::session::{CheckOptions, Checked, MemoryModules, check_with};
w : (b : Bool) → Two (Row b big) (Box (double shut)) → Two (Row b big) (Box (plus shut shut))
w b x = x
W {M = M} m b = (n : ℕ) → Two (Row b big) (Two M (Box n))
waits : (b : Bool) (m : ℕ) → Path (Type 0) (Both m b m) (Both (shut m) b m)
Waits b (suc n) = T (odd (times (suc n) (ten (ten (none n)))) b) × Waits b n
waits b m = refl
Waits b zero = ⊥
zero + n = n
{}",
{}",
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
◌+◌ : ℕ → ℕ → ℕ
