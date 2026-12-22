


























































































































































































                    "{name}: {}",
                    (d.obligations.iter()).map(|o| (o.origin.describe.clone(), o.note.clone()));
                    .collect::<Vec<_>>(),
                    .iter()
                    .map(|(_, said)| said.clone())
                    [EK::CannotInfer],
                    d.assumed,
                    d.errors.len(),
                    d.goals.len(),
                    d.status,
                    owed.collect::<Vec<_>>(),
                    refused(c, name),
                    said(c, name)
                "`{word}` is no hole: antt reads it as `_`, with its arguments and projections, as it reads what a goal prints. For a hole, write `?`, or `?name` with a name that is not all digits"
                "a-hole",
                "hole_named_like_a_level",
                "named",
                "projected_hole",
                "synthesized",
                "the level that is written here is at least `{least}`, whatever stands for its blank, and the level that is needed here is `{needed}`, which is not"
                "written",
                "written-at-a-term",
                "written_and_projected",
                "{sealed} {sort}"
                "{word}L{k} {{κ}} : ℕ → {sort}\n{}L{k} n = L{1} {{κ}} n × L{1} {{κ}} n\n\n",
                (
                (Status::Unsolved, 1)
                (told("written").0, told("written").4.len()),
                )
                );
                ..CheckOptions::on(stack)
                .contains("the level argument {l} of `is`"),
                .words()
                allow_holes,
                assert_eq!(
                assert_eq!(d.status, Status::Admitted, "{:?}", d.errors);
                d.notes
                d.status,
                d.steps.elaboration
                k - 1
                let d = c.decls.iter().find(|d| d.name == name).expect(name);
                let d = c.decls.iter().find(|d| d.name == name).expect(name);
                let owed =
                opens(k - 1),
                steps("omitted") < steps("written") + 1_000,
             omitted : L20 {{1}} zero → ℕ\n{1}omitted x = take x\n\n\
             take {{κ}} : L20 {{κ}} zero → ℕ\ntake y = zero\n\n\
             written : L20 {{1}} zero → ℕ\n{1}written x = take {{1}} x\n",
             {word}L0 {{κ}} : ℕ → {sort}\nL0 n = One\n\n{}\
            "a-numeral",
            "a-projection",
            "a-term",
            "abbrev L{k} : ℕ → Type 0\nL{k} n = L{0} n × L{0} (suc n)\n\n",
            "an-argument",
            "an-end",
            "an-item",
            "applied",
            "argument",
            "as-a-goal-prints-it",
            "as-a-sort-is-printed",
            "as-a-type",
            "as-a-type",
            "as_a_type",
            "at-the-root",
            "at-two-places",
            "bare",
            "beside-a-number",
            "beside-a-parameter",
            "beside-a-term",
            "bound-by-a-let",
            "boxed",
            "by_a_form",
            "by_a_later_clause",
            "by_name",
            "by_number",
            "family",
            "inside",
            "inside-a-term",
            "omitted",
            "one-level-will-do",
            "printed",
            "printed-universe",
            "record One {{π}} : Type π where\n\nabbrev Sort {{π}} : Type (π + 1)\nSort = Type π\n\n\
            "successor",
            "the universe level of this blank, which stands as a type",
            "the-parameter-alone",
            "the-parameter-drops",
            "twice",
            "two-blanks",
            "under-a-dimension",
            "under-a-successor",
            "under-max",
            "under_a_binder",
            "universe",
            "uses",
            "{found:?}"
            "{owed:?}"
            "{rewritten:?}"
            "{}",
            "{}",
            "{}",
            "{}",
            "{}",
            "{}",
            "{}",
            "{}",
            "{}",
            &src,
            (
            (1..=20).map(layer).collect::<String>(),
            )
            )
            );
            );
            );
            )]
            .collect();
            .collect();
            .decls
            .expect("left-open");
            .expect("several-will-do");
            .find(|d| d.name == "left-open")
            .find(|d| d.name == "several-will-do")
            .iter()
            .map(|o| (o.origin.describe.as_str(), o.note.as_deref()))
            .map(|o| (o.origin.describe.as_str(), o.note.as_deref()))
            [EK::CannotInfer],
            [EK::ConstructorOfWrongType],
            [EK::ConstructorOfWrongType],
            [EK::ConstructorOfWrongType],
            [EK::ExpectedType],
            [EK::ExpectedType],
            [EK::TypeMismatch],
            [EK::TypeMismatch],
            ] {
            admitted(c, name);
            admitted(c, name);
            admitted(c, name);
            admitted(c, name);
            admitted(c, name);
            admitted(c, name);
            admitted(c, name);
            admitted(c, name);
            admitted(c, name);
            admitted(c, name);
            assert!(
            assert!(d.errors.is_empty(), "{name}: {}", said(c, name));
            assert!(d.goals.is_empty(), "{:?}", d.goals);
            assert!(of(name).notes.iter().any(says), "{name}");
            assert!(said(c, name).contains(&words), "{}", said(c, name));
            assert!(steps(name) < steps("written") + 60, "{name}");
            assert_eq!(
            assert_eq!((d.status, d.assumed), (Status::Admitted, false));
            assert_eq!(d.goals.len(), 1, "{name}");
            assert_eq!(d.goals.len(), 1, "{name}: {:?}", d.goals);
            assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
            assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
            assert_eq!(d.status, Status::Rejected, "{name}: {}", said(c, name));
            assert_eq!(d.status, Status::Rejected, "{name}: {}", said(c, name));
            assert_eq!(of(name).signature, Signature::HasHoles);
            assert_eq!(of(name).status, Status::Admitted, "{:?}", of(name).errors);
            assert_eq!(of(name).status, Status::Unsolved, "{name}");
            assert_eq!(refused(c, name), [EK::TypeMismatch], "{}", said(c, name));
            assert_eq!(refused(c, name), [EK::TypeMismatch], "{}", said(c, name));
            assert_eq!(told("applied"), told("written"));
            assert_eq!(told("printed"), told("written"));
            CheckOptions {
            d.steps.elaboration
            false => String::new(),
            for name in [
            format!(
            found.errors[0]
            k - 1
            let d = c.decls.iter().find(|d| d.name == "f").expect("f");
            let d = c.decls.iter().find(|d| d.name == name).expect(name);
            let d = c.decls.iter().find(|d| d.name == name).expect(name);
            let d = c.decls.iter().find(|d| d.name == name).expect(name);
            let d = c.decls.iter().find(|d| d.name == name).expect(name);
            let d = c.decls.iter().find(|d| d.name == name).expect(name);
            let d = c.decls.iter().find(|d| d.name == name).expect(name);
            let says = |(_, note): &(_, String)| note.contains("leaves a level to the body");
            let steps = |name: &str| {
            let told = |name: &str| {
            let words = format!(
            opens(20)
            owed.contains(&(blank, Some("nothing decides it: write the level"))),
            refused(c, "a-cofibration"),
            refused(c, "a-dimension-behind-a-let"),
            refused(c, "a-function"),
            refused(c, "a-text-inside"),
            refused(c, "as-a-type"),
            refused(c, "beside-a-literal"),
            refused(c, "ill-typed"),
            refused(c, "none-will-do"),
            rewritten.notes.iter().any(|it| it.1.contains(named)),
            said(c, "a-cofibration")
            said(c, "a-dimension-behind-a-let")
            said(c, "a-function")
            said(c, "a-text-inside")
            said(c, "as-a-type")
            said(c, "beside-a-literal")
            said(c, "f")
            said(c, "f").contains("`nope` is not in scope"),
            said(c, "ill-typed")
            said(c, "none-will-do")
            Some("it is decided by the type that fills the blank: write that type"),
            true => format!("unfolding L{k}\n"),
            unreachable!("four")
            vec![format!(
            }
            },
            };
            };
        "\
        "record One {{π}} : Type π where\n\nabbrev L0 : ℕ → Type 0\nL0 n = One\n\n{}{}",
        "{name}: {} {owed:?}",
        "{pick}\
        "{pick}\
        (1..=8).map(layer).collect::<String>(),
        )
        ))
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
        .collect::<Vec<_>>()
        .join("\n")
        // (well typed under `i = 0`; the blank itself is owed, as `_` would be there)
        // A check that is dropped takes its conditions with it. Nothing decides this level. The first try's blank is set to 0 when the try is dropped,
        // and 0 is not at least 1: were its condition still looked at, the declaration would be refused. The second try's blank is owed.
        ] {
        ] {
        ] {
        ] {
        ] {
        ] {
        ] {
        admitted(c, "never");
        admitted(c, "t");
        admitted(c, "waits");
        admitted(c, "waits_too");
        admitted(c, "written");
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(owed.contains(&level), "{owed:?}");
        assert!(said.contains("a level cannot be left blank here"), "{said}");
        assert!(said.contains("expected type `Box ℕ`"), "{said}");
        assert!(said.contains("level argument {l} of `Fml`"), "{said}");
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(d.map(|d| d.status), Some(Status::Unsolved));
        assert_eq!(d.status, Status::Unsolved);
        assert_eq!(d.status, Status::Unsolved);
        assert_eq!(d.status, Status::Unsolved);
        assert_eq!(d.status, Status::Unsolved, "{}", said(c, "f"));
        assert_eq!(d.status, Status::Unsolved, "{}", said(c, "left-open"));
        assert_eq!(d.status, Status::Unsolved, "{}", said(c, "several-will-do"));
        assert_eq!(g.status, Status::Admitted, "{:?}", g.errors);
        assert_eq!(of("admitted"), (Status::Admitted, note("?7")));
        assert_eq!(of("decided_beside_a_hole").signature, Signature::Admitted);
        assert_eq!(of("refused"), (Status::Rejected, note("?0")));
        assert_eq!(of("unsolved"), (Status::Unsolved, note("?0")));
        assert_eq!(of("written"), (Status::Admitted, Vec::new()));
        assert_eq!(owed.count(), 1, "{:?}", d.obligations);
        assert_eq!(owed.len(), 2, "{owed:?}");
        assert_eq!(refused(c, "D"), [EK::CannotInfer]);
        assert_eq!(refused(c, "under-it"), [], "{}", said(c, "under-it"));
        d.goals[1].goal.as_ref().expect("a type").glued.clone()
        d.status,
        f(&check_file_with(
        for (name, least, needed) in [("f", "ℓ", "κ"), ("under-a-successor", "ℓ + 1", "κ + 1")]
        for d in &c.decls {
        for d in &c.decls {
        for name in [
        for name in [
        for name in [
        for name in [
        for name in [
        for name in [
        for name in [
        for name in ["a-hole-inside", "a-probe-inside", "a-probe"] {
        for name in ["bare", "applied", "to-a-dimension"] {
        for name in ["f", "g", "level-like"] {
        for name in ["ill_typed_before", "ill_typed_behind"] {
        for name in ["omitted", "blank"] {
        for name in ["open_beside_a_hole", "beside_a_tactic"] {
        for name in ["other", "Other", "Another"] {
        for name in ["plain", "beside-zero", "under-a-successor"] {
        for name in ["shut", "recursive", "by_a_line", "a_term", "of_the_header"] {
        for name in ["the-join-first", "the-join-last"] {
        for name in ["whole", "codomain", "printed", "binder"] {
        format!(
        let [.., found, rewritten] = &c.decls[..] else {
        let blank = "a level that is written as a blank";
        let blank = "a level that is written as a blank";
        let d = (c.decls.iter())
        let d = c
        let d = c.decls.iter().find(|d| d.name == "f").expect("f");
        let d = c.decls.iter().find(|d| d.name == "f").expect("f");
        let d = c.decls.iter().find(|d| d.name == "f").expect("f");
        let d = c.decls.iter().find(|d| d.name == "f").expect("f");
        let d = c.decls.iter().find(|d| d.name == "f").expect("f");
        let d = c.decls.iter().find(|d| d.name == "undecided");
        let g = c.decls.last().expect("g");
        let layer = |k: u32| {
        let level = (
        let named = "lacks the level argument {l} of `is`";
        let note = |word: &str| {
        let of = |name: &str| c.decls.iter().find(|d| d.name == name).expect(name);
        let of = |name: &str| {
        let opens = |k: u32| match sealed {
        let owed = (d.obligations.iter()).filter(|o| o.origin.describe == blank);
        let owed: Vec<_> = (d.obligations.iter())
        let owed: Vec<_> = (d.obligations.iter())
        let said = said(c, "D");
        let said = said(c, "lower");
        let said = said(c, "wrong");
        let src = format!(
        let steps = |name: &str| {
        let word = if sealed { "" } else { "abbrev " };
        said(c, name)
        Status::Admitted,
        use crate::report::Signature;
        with(&src, move |c| {
        with_flag(src, allow_holes, |c| {
        with_flag(src, allow_holes, |c| {
        with_flag(src, allow_holes, |c| {
        {
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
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
        };
        };
        };
        };
        };
        };
    (d.errors.iter().map(|e| e.message.to_string()))
    );
    );
    );
    );
    allow_holes: bool,
    antt_terms::with_large_stack(move |stack| {
    assert_eq!(
    assert_eq!(goal, "Vec (?2 A k v) (?0 A k v)");
    d.errors.iter().map(|e| e.kind.clone()).collect()
    f: impl FnOnce(&Checked) -> R + Send + 'static,
    for (sealed, sort) in [(false, "Type κ"), (true, "Type κ"), (false, "Sort {κ}")] {
    for allow_holes in [false, true] {
    for allow_holes in [false, true] {
    for allow_holes in [false, true] {
    it : W q (x _)
    it : W q (x _) → Another q x
    let d = c.decls.iter().find(|d| d.name == name).expect(name);
    let d = c.decls.iter().find(|d| d.name == name).expect(name);
    let d = c.decls.iter().find(|d| d.name == name).expect(name);
    let goal = with(&shown, |c| {
    let layer = |k: u32| {
    let owed: Vec<_> = d.obligations.iter().map(|o| &o.origin.describe).collect();
    let pasted = format!(
    let pick = "\
    let shown = format!(
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = format!(
    let src = format!("{PRELUDE}{src}");
    loop : (y : Y) (i : 𝕀) → Y [ i = 0 ↦ y ]
    src: &str,
    with(&pasted, |c| admitted(c, "f"));
    with(&src, |c| {
    with(src, |c| admitted(c, "f"));
    with(src, |c| admitted(c, "f"));
    with(src, |c| admitted(c, "late"));
    with(src, |c| assert_eq!(refused(c, "f"), [EK::TypeMismatch]));
    with(src, |c| {
    with(src, |c| {
    with(src, |c| {
    with(src, |c| {
    with(src, |c| {
    with(src, |c| {
    with(src, |c| {
    with(src, |c| {
    with(src, |c| {
    with(src, |c| {
    with(src, |c| {
    with(src, |c| {
    with(src, |c| {
    with(src, |c| {
    with(src, |c| {
    with(src, |c| {
    with(src, |c| {
    with(src, |c| {
    with(src, |c| {
    with(src, |c| {
    with(src, |c| {
    with(src, |c| {
    with(src, |c| {
    with(src, |c| {
    with(src, |c| {
    with(src, |c| {
    with(src, |c| {
    with(src, |c| {
    with(src, |c| {
    with_flag(src, false, f)
    with_flag(src, true, |c| {
    x : Y → X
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
    });
    });
    };
  a : A
  a : A
  a : A
  abbrev blank : L8 k → Box {_} ℕ
  abbrev inside : A → Type _
  abbrev of_the_header : Type _
  abbrev omitted : L8 k → Box {1} ℕ
  abbrev V : (q : Fml {l}) → F (T q q) → Type 0
  abbrev W : (q : Fml {l}) → F (T q) → Type 0
  abbrev written : L8 k → Box {1} ℕ
  b : Type 0
  b : Type β
  big : Big
  blank = text {1} {A = ℕ} x
  cons : (n : ℕ) → A → Vec A n → Vec A (suc n)
  d : D
  data Another (q : Fml {l}) (x : (n : ℕ) → F n) : Type 0 where
  data X : Type (1 ⊔ _) where
  data Y : Type (1 ⊔ _) where
  holds : A → Type π
  inside x = A × Type 0
  loop : Path {_} D d d
  lower : (p : Fml {0}) → ((y : _) → F (T p y)) → (q : Fml {l}) → V q _ → ℕ
  lower p y q n = n
  nil : Vec A zero
  of_the_header = ℕ × A
  omitted = text {A = ℕ} x
  other : (q : Fml {l}) (x : (n : ℕ) → F n) → W q (x _) → ℕ
  other q x n = n
  p : Type l
  path again : (x : Late) → Path {3} Late x x
  point : One → Late
  record Other (q : Fml {l}) (x : (n : ℕ) → F n) : Type 0 where
  suc : ℕ → ℕ
  sup : (x : A) → (F x → W A F) → W A F
  true false : Bool
  true false : Bool
  two : (m n : ℕ) → Two m n
  V q x = ℕ
  W q x = ℕ
  written = text {1} {A = ℕ} x
  zero : ℕ
"
"
"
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
) -> R {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A blank as antt prints it, `?0 k` and `?ℓ3`, is read as a blank, and `_` is read as a level and where a type is read: a goal
//! that shows a blank can be pasted back.
/// (as the rule now stands). The texts have the shapes of the goals of `port/collections`:
/// `?` and a name that is more than digits is a hole, as before. So is `?ℓ3` where a term is read: antt prints none there.
/// `_ + 1` is, and `(ℓ ⊔ _) + 1` is the successor of a level. So neither is `ℓ ⊔ 1` or `κ ⊔ (ℓ + 1)`, though both are large enough: no level's
/// `_`, or a printed blank, where a type is read: an annotation, a codomain, a binder's type.
/// `allow_holes`: `antt check --allow-holes`.
/// `name` is admitted. (That it has no error would not say so: an unsolved declaration has none.)
/// A blank in a data type's sort is the join of the levels of its indices, its fields and what its recursive fields take.
/// A blank in a record's sort is the join of its fields' levels.
/// A blank stands for a level that can be written. Where each blank has an offset, the one blank has the least of them: `0 ⊔ (_ + 1)` is read as
/// A blank type that nothing decides owes the type, and its universe level with it. Neither is told to write level arguments, which a blank has not.
/// a function's blank at `n` and at `suc n`; a motive's, as a type, with a second argument that holds another blank; a projection of a variable.
/// A hole inside such an argument is a hole of the declaration, and so is a probe inside it or for the whole of it: none is lost.
/// A level with a blank under `⊔` is one blank with a condition: `ℓ ⊔ _` stands for the levels that are at least `ℓ`.
/// A level's blank, written `_` or as antt prints it, alone or inside a level.
/// A numeral or an end of the interval among the arguments is passed over as a variable is. Its meaning would come from the type of the blank's
/// A projection belongs to the blank's spine, as an argument does: the whole is the blank. What is applied behind it is typed like any other argument.
/// A tactic that waits for an open level, or takes it for a fixed one, says whose it is.
/// A written `_` that is applied or projected is refused as it always was.
/// A wrong word beside a blank is still refused.
/// An argument that is more than a variable is typed, and kept in the term for the kernel to type; the whole is still the blank alone
/// An inner call leaves the outer call's level alone, so it can still wait for `p`. A call in the wrong universe is refused whole.
/// and `x` is a successor. Both are refused.
/// arguments are passed over with the rest, and under one that can they are typed under it.
/// as it was. It is solved where the solver can drop the parameter, and where only one level will do: `ℓ ⊔ (?x + 1) = ℓ ⊔ (κ + 1)` has the one
/// Bare, and applied to variables, a dimension among them: each is the blank, which the type of `v` decides.
/// Beside a parameter whose offset is below the blank's, the levels that the written one stands for are no such set, and it is read blank by blank,
/// check waits for its type"). Here the `elim` has no motive until the later argument `big` decides `{B}`. The second text is the control, with the level written.
/// If the two universes decide nothing yet, nothing is left waiting: a tactic's entry with a blank is read as before.
/// In a signature a level's blank that nothing decides is owed like any other: the declaration is not admitted.
/// It is no hole: with the flag or without it, the declaration is admitted whole and shows no goal.
/// It is read where a written `let` is: after the rules that go by the expected type alone. So under a hypothesis that can never hold the
/// No text is dropped unchecked: an ill-typed argument is refused at its own place, with the refusal that such a term gets anywhere. So is one
/// Nothing else is read so: a named argument, a hole for a whole argument or under a projection (nothing says its type), a blank where no type is expected.
/// One number written twice is two blanks.
/// One that nothing decides is owed once, however many blanks were written.
/// One that nothing decides is owed, and told as a level that is written as a blank.
/// parameter, which the text does not show. One inside a larger argument is typed with it. The last two are goals as antt prints them.
/// refused. A `_` draws no such note.
/// So a goal's `Type (ℓ ⊔ ?ℓ3)` is pasted back and solved. Otherwise the blank would stay open, since `ℓ ⊔ ?x = ℓ ⊔ κ` has no one
/// solution `κ`, since `?x + 1` cannot hold `ℓ` (the shape that seven goals of a math library print). Beside a number
/// solution, and the declaration would be "unsolved".
/// successor is one of those.
/// that has parts and whose type cannot be synthesized. A literal inside an argument is typed with it, also beside a literal that is passed over.
/// that is high enough several will do, `κ` and `κ ⊔ 1` here, and it stays open. Where none will do it is refused.
/// The `elim` waits for the level of `both`. Read at once, its `assumption` would meet `b` before its type is known.
/// The argument does not decide the blank, which is what the expected type makes of it, whatever it was printed at.
/// The body of an `abbrev` that does not name itself and has no `unfolding` line decides the levels that its signature leaves open. No other body does.
/// The condition is held to: `ℓ ⊔ _` is never a level that is not at least `ℓ`. The refusal says so, where the level is written.
/// The kinds of `name`'s refusals; none if it is admitted.
/// The level argument of a path constructor's type has to be written, or left out.
/// The levels at the end of a call's type meet those of the expected type before the arguments are checked, so no comparison is made for their sake.
/// The names among its arguments are looked up.
/// The signature of `W` decides the level that the block's header leaves open, and a use of `W` decides it for its neighbors. One that has decided a level otherwise is refused, and is told whose the other is.
/// To read such a level posts no constraint, so a check that reads one and is refused for want of a type may still wait for that type (spec §4.5 "A
/// Two calls of one family at levels that are not known to agree tell their universes first, so an open level costs no unfolding.
/// Two calls that differ in the order of two arguments come to the same equations on `x` in two orders, and no level solves both: `x` is `m`,
/// What a goal with a blank shows is read back at its hole, with the term put back.
/// What nothing decides is owed as a `_` is, in the same words, with the flag too: it is never admitted by its signature.
/// Whoever wrote `?0` hears what it was read as, once for a declaration: where the declaration is admitted, where it is unsolved and where it is
a-cofibration : (k : ℕ) → Vec ℕ k → (i : 𝕀) → Vec ℕ k
a-cofibration k v i = let h : Vec ℕ (?0 k (i = 0)) = v in h
a-dimension-behind-a-let : (k : ℕ) → Vec ℕ k → (i : 𝕀) → Vec ℕ k
a-dimension-behind-a-let k v i = let h : Vec ℕ (?0 k (let a : ℕ = zero in i)) = v in h
a-function : (k : ℕ) → Vec ℕ k → Vec ℕ k
a-function k v = let h : Vec ℕ (?0 k (λ x. x)) = v in h
a-hole : (k : ℕ) → Vec ℕ k → Vec ℕ k
a-hole k v = let h : Vec ℕ (?0 k ?x) = v in h
a-hole-inside : (k : ℕ) → Vec ℕ k → Vec ℕ k
a-hole-inside k v = let h : Vec ℕ (?0 (suc ?x)) = v in h
a-numeral : (k : ℕ) → Vec ℕ k → Vec ℕ k
a-numeral k v = let h : Vec ℕ (?0 k 7) = v in h
a-probe : (k : ℕ) → Vec ℕ k → Vec ℕ k
a-probe k v = let h : Vec ℕ (?0 k {! suc k !}) = v in h
a-probe-inside : (k : ℕ) → Vec ℕ k → Vec ℕ k
a-probe-inside k v = let h : Vec ℕ (?0 (suc {! k !})) = v in h
a-projection : (p : ℕ × ℕ) → (f : ℕ → ℕ) → Vec ℕ (f p.0) → Vec ℕ (f p.0)
a-projection p f v = let h : Vec ℕ (?14 p f v p.0) = v in h
a-term : (k : ℕ) → Vec ℕ k → Vec ℕ k
a-term k v = let h : Vec ℕ (?0 (suc k)) = v in h
a-text-inside : (k : ℕ) → Vec ℕ k → Vec ℕ k
a-text-inside k v = let h : Vec ℕ (?0 k (suc \"ab\")) = v in h
a_term = nil
abbrev a_term : Vec ℕ _
abbrev ap'' : {A B : Type 2} (f : A → B) → B → ℕ
abbrev beside_a_tactic : Type _
abbrev boxed : Box {_, _} ℕ
abbrev by_a_form : Type _
abbrev by_a_later_clause : ℕ → Type _
abbrev by_a_line : Type _
abbrev decided_beside_a_hole : Type _
abbrev F {a b} : ℕ → Type (a ⊔ b)
abbrev family {κ} : Type κ → Type _
abbrev k {u} : ℕ → Big
abbrev left-open : ℕ
abbrev omitted : One
abbrev open_beside_a_hole : Type _
abbrev recursive : ℕ → Type _
abbrev t : ℕ
abbrev text {π} : {A : Type 0} → L8 zero → L8 zero → Box {π} A
abbrev written : ℕ
admitted : (k : ℕ) → Vec ℕ k → Vec ℕ k
admitted k v = let h : Vec ℕ (?7 k) = v in let i : Vec ℕ ?8 = v in h
an-argument A B f = same {ℓ ⊔ _} (A → B) f
an-argument {ℓ κ} : (A : Type ℓ) (B : Type κ) → (A → B) → A → B
an-end : (k : ℕ) → Vec ℕ k → Vec ℕ k
an-end k v = let h : Vec ℕ (?0 k 0) = v in h
an-item : (k : ℕ) → Vec ℕ k → Vec ℕ k
an-item k v = let h : Vec ℕ (?0 zero) = v in h
ap'' f b = zero
applied : (k : ℕ) → Vec ℕ k → Vec ℕ k
applied : (k : ℕ) → Vec ℕ k → Vec ℕ k
applied : ℕ → ℕ
applied k = ?0 k
applied k v = let h : Vec ℕ (((?0 (suc k)).hom.at k (suc k)).1 k) = v in h
applied k v = let h : Vec ℕ (?12 k v) = v in h
argument : (A : Type 0) → A → A
argument A a = same {_} A a
as-a-goal-prints-it A a = let T : Type (κ ⊔ (?ℓ31 + 1)) = A in a
as-a-goal-prints-it {ℓ κ} : (A : Type (κ ⊔ (ℓ + 1))) → A → A
as-a-sort-is-printed A B a = let U : Type ((ℓ + 1) ⊔ (?ℓ3 + 1)) = Type (ℓ ⊔ κ) in a
as-a-sort-is-printed {ℓ κ} : (A : Type ℓ) (B : Type κ) → A → A
as-a-type : (A : Type 0) → A → A
as-a-type : (A : Type 0) → A → A
as-a-type : (M : (k : ℕ) → Vec ℕ k → Type 0) → (s : (k : ℕ) → (v : Vec ℕ k) → M k v → M (suc k) (step (cons k zero v))) → (k : ℕ) → (v : Vec ℕ k) → M k v → M (suc k) (step (cons k zero v))
as-a-type A a = let h : ?0 A a (suc true) = a in h
as-a-type A a = let h : ?0 A a 1 = a in h
as-a-type M s = let hh : (k : ℕ) → (v : Vec ℕ k) → ?29 M s k v → ?29 M s (suc k) (step {n = ?28 M s k v} (cons k zero v)) = s in hh
as_a_type : (k : ℕ) → Vec ℕ k → Vec ℕ k
as_a_type k v = let h : (?0 k).carrier (suc k) = v in h
at u g = record {}
at {π} : {A : Type 0} → One {π} → (A → ℕ) → Box (One {π})
at-the-root : (k : ℕ) → Two k zero
at-the-root k = let h : Two (?0 k 0) 0 = two k zero in h
at-two-places : {β : Type 0} → (r : β → β → Type 0) → (f : ℕ → β) → ((n : ℕ) → r (f n) (f (suc n))) → (n : ℕ) → r (f n) (f (suc n))
at-two-places {β} r f h = let hh : (n : ℕ) → r (?0 β r f h n) (?0 β r f h (suc n)) = h in hh
bare : (k : ℕ) → Vec ℕ k → Vec ℕ k
bare : Vec ℕ zero → Vec ℕ zero
bare k v = let h : Vec ℕ ?0 = v in h
bare v = let h : Vec ℕ (?0).fst.1 = v in h
beside-a-literal : (k : ℕ) → Vec ℕ k → Vec ℕ k
beside-a-literal k v = let h : Vec ℕ (?0 0 (suc true)) = v in h
beside-a-number A a = let T : Type (_ ⊔ 3) = A in a
beside-a-number {ℓ} : (A : Type (ℓ ⊔ 3)) → A → A
beside-a-parameter A B a = let T : Type (ℓ ⊔ ?ℓ3) = (A → B) in a
beside-a-parameter {ℓ κ} : (A : Type ℓ) (B : Type κ) → A → A
beside-a-term : (k : ℕ) → Vec ℕ k → Vec ℕ k
beside-a-term k v = let h : Vec ℕ (?0 1 (suc k) 0) = v in h
beside-zero A x = let T : Type (0 ⊔ (_ + 1)) = A in x
beside-zero {ℓ} : (A : Type (ℓ ⊔ 1)) → A → A
beside_a_tactic = let n : ℕ = ? in let m : ℕ = assumption in Vec ℕ m
big = zero
big {l} : ℕ
binder : (A : Type 0) → A → A
binder A a = let f : A → A = λ (x : _). x in f a
both f a b o n = record {}
both {π} : {A B : Type 0} → (A → B → One {π} × ℕ) → A → B → One {π} → (n : ℕ) → At {π} n
bound-by-a-let : (k : ℕ) → Two k k
bound-by-a-let k = let h : (let b : ℕ = ?0 k 0 in Two b b) = two k k in h
box A = record {}
box {π} : (A : Type π) → Box A
boxed = record { a = zero; b = Type 1 }
by_a_form = unfold Shut in in_it
by_a_later_clause (suc n) = ℕ
by_a_later_clause zero = One
by_a_line = in_it
by_name : (k : ℕ) → Vec ℕ k → Vec ℕ k
by_name k v = let h : Vec ℕ (?0 k).fst = v in h
by_number : (k : ℕ) → Vec ℕ k → Vec ℕ k
by_number k v = let h : Vec ℕ (?0 k).0 = v in h
codomain : (A : Type 0) → A → A
codomain A a = let f : A → _ = λ x. x in f a
const PRELUDE: &str = "\
data Big : Type 2 where
data Bool : Type 0 where
data Bool : Type 0 where
data D : Type 0 where
data Indexed : Type 1 → Type _ where
data Late : Type _ where
data Two : ℕ → ℕ → Type 0 where
data Vec (A : Type 0) : ℕ → Type 0 where
data W {a b} (A : Type a) (F : A → Type b) : Type _ where
data ℕ : Type 0 where
decided_beside_a_hole = let p : Type 0 = ? in p
e x n = λ _. n
e {a b} : F {a, b} zero → (n : ℕ) → Path ℕ n n
f : (A : Type _) → A → A
f : (j k : ℕ) → Vec ℕ j → Vec ℕ k → ℕ
f : (k : ℕ) → Vec ℕ (suc k) → Vec ℕ (suc k)
f : (k : ℕ) → Vec ℕ k → Vec ℕ k
f : (k : ℕ) → Vec ℕ k → Vec ℕ k
f : (k : ℕ) → Vec ℕ k → Vec ℕ k
f : {{A : Type 0}} (k : ℕ) → Vec A k → ℕ
f : {{A : Type 0}} (k : ℕ) → Vec A k → ℕ
f : ℕ
f : ℕ
f : ℕ
f = ?h0
f = let g : _ → ℕ = λ x. zero in zero
f = let U : Type (_ + 1) = Type _ in zero
f A a = a
f A a = let g : Type (ℓ ⊔ _ ⊔ _) → A = λ X. a in a
f A B a = let T : Type (ℓ ⊔ _) = B in a
f j k v w = let h : Vec ℕ (?0 j k) = v in let i : Vec ℕ (?0 j k) = w in zero
f k v = let h : Vec (Vec ℕ zero) (?0 k) = v in h
f k v = let h : Vec ℕ (?0 k nope) = v in h
f k v = let h : Vec ℕ (?0 k zero) = v in h
f k v = let h : Vec ℕ (?0 k) = v in h
F n = One {a} × One {b}
f {{A = A}} k v = pick ?a ?b
f {{A = A}} k v = pick k (let h : {goal} = v in h)
f {ℓ κ} : (A : Type ℓ) (B : Type κ) → A → A
f {ℓ} : (A : Type ℓ) → A → A
family M = M → Type 1
floor A = F A
floor {κ} : Type κ → Type (2 ⊔ κ)
fn a_blank_is_read_as_a_level() {
fn a_blank_is_read_where_a_type_is_read() {
fn a_blank_type_that_nothing_decides_is_told() {
fn a_blank_under_a_maximum_is_solved() {
fn a_blank_under_a_maximum_stands_for_no_lower_level() {
fn a_blank_under_a_maximum_that_nothing_decides_is_owed_once() {
fn a_blank_with_an_offset_above_a_parameters_is_read_by_itself() {
fn a_blank_with_an_offset_stands_for_a_successor() {
fn a_calls_levels_are_read_before_its_arguments() {
fn a_check_that_reads_a_blank_under_a_maximum_may_still_wait() {
fn a_data_types_level_is_found_from_what_it_holds() {
fn a_hole_or_a_probe_in_an_argument_of_a_printed_blank_is_a_goal() {
fn a_level_is_read_off_two_calls_of_one_family() {
fn a_levels_blank_that_nothing_decides_is_told() {
fn a_name_among_its_arguments_has_to_be_in_scope() {
fn a_named_hole_is_still_a_hole() {
fn a_numeral_or_an_end_among_the_arguments_of_a_printed_blank_is_passed_over() {
fn a_path_constructors_level_is_not_left_blank() {
fn a_printed_blank_is_read_with_the_variables_that_it_is_applied_to() {
fn a_projection_of_a_printed_blank_is_the_blank() {
fn a_records_level_is_found_from_its_fields() {
fn a_signatures_blank_level_is_not_generalized() {
fn a_tactic_names_the_open_level_of_a_hypothesis() {
fn a_use_of_a_sibling_decides_a_level_of_the_header() {
fn admitted(c: &Checked, name: &str) {
fn an_abbrevs_body_decides_an_open_level() {
fn an_argument_of_a_printed_blank_does_not_decide_the_blank() {
fn an_argument_of_a_printed_blank_that_has_to_be_typed_and_cannot_be_is_refused() {
fn an_elim_in_a_call_still_waits_for_its_level() {
fn applied_to_more_than_variables_it_is_the_blank_and_they_are_typed() {
fn at_a_partial_type_its_arguments_are_read_under_the_hypothesis() {
fn equations_that_no_level_solves_are_refused_in_either_order() {
fn it_is_no_hole() {
fn its_author_is_told_what_it_was_read_as() {
fn levels_read_ahead_cost_no_wait_and_no_words() {
fn one_that_nothing_decides_is_owed_as_an_underscore_is() {
fn refused(c: &Checked, name: &str) -> Vec<EK> {
fn said(c: &Checked, name: &str) -> String {
fn the_number_says_nothing() {
fn universes_that_decide_nothing_leave_nothing_waiting() {
fn what_a_goal_with_a_blank_shows_is_read_back() {
fn what_else_a_printed_blank_stands_under_is_refused() {
fn what_stands_beside_it_is_checked() {
fn with<R: Send + 'static>(src: &str, f: impl FnOnce(&Checked) -> R + Send + 'static) -> R {
fn with_flag<R: Send + 'static>(
found = let e = is in search
found {l} : Path ℕ (big {l}) zero
g : F {0, 1} zero → (n : ℕ) → Path ℕ n n
g : ℕ
g = ?0h
g x n = search (e x _)
h1 A B = zero
h1 {κ x} : (A : Type (κ ⊔ (x + 1))) → (B : Type x) → ℕ
h2 B A = zero
h2 {κ x} : (B : Type x) → (A : Type (κ ⊔ (x + 1))) → ℕ
hole_named_like_a_level : (k : ℕ) → Vec ℕ k → Vec ℕ k
hole_named_like_a_level k v = let h : Vec ℕ (?ℓ3 k).0 = v in h
ill-typed : (k : ℕ) → Vec ℕ k → Vec ℕ k
ill-typed k v = let h : Vec ℕ (?0 (suc true)) = v in h
ill_typed_before : (k : ℕ) → Vec ℕ k → Vec ℕ k
ill_typed_before k v = let h : Vec ℕ (?0 (suc v)).0 = v in h
ill_typed_behind : (k : ℕ) → Vec ℕ k → Vec ℕ k
ill_typed_behind k v = let h : Vec ℕ ((?0 k).0 (suc v)) = v in h
in_it : Shut
in_it = ℕ
inner : {A : Type 0} → (A → ℕ) → Box (One {0})
inner g = record {}
inside-a-term : (k : ℕ) → Vec ℕ k → Vec ℕ k
inside-a-term k v = let h : Vec ℕ (?0 k (suc 7)) = v in h
is = λ _. zero
is {l} : Path ℕ (big {l}) zero
joined A = R A
joined {κ} : Type κ → Type (1 ⊔ κ)
k : ℕ → One {1} × ℕ
k n = (record {}, n)
k n = big
late : One {1} → ℕ → At {1} zero
late o r = both (λ a b. elim r [ zero ↦ k a | suc n ↦ of_one assumption ]) zero (same (One {0}) record {}) o zero
least : Type 0
least = E
left-open = ap'' (λ (r : Big). elim (k {1 ⊔ _} zero) [ big ↦ big ]) big
level-like : ℕ
level-like = ?ℓ3
mod _ (A : Type _) where
mod _ (k : ℕ) (x : L8 k) where
mod _ {l} (T : Fml → Fml → ℕ) (F : ℕ → Type 0) where
mod _ {l} (T : Fml → ℕ) (F : ℕ → Type 0) where
mod _ {ℓ} (A : Type ℓ) where
mutual
named : (k : ℕ) → Vec ℕ k → Vec ℕ k
named k v = let h : Vec ℕ (?0 {n = k}) = v in h
never : [ 0 = 1 ] → ℕ
never = ?0 (suc true)
none-will-do A a = let T : Type (ℓ ⊔ (_ + 2)) = A in a
none-will-do {ℓ κ} : (A : Type (ℓ ⊔ (κ + 1))) → A → A
of_one : One {0} → One {1} × ℕ
of_one x = (record {}, zero)
omitted = let it : One {3} = record {} in it
one-level-will-do A a = let T : Type (ℓ ⊔ (_ + 1)) = A in a
one-level-will-do {ℓ κ} : (A : Type (ℓ ⊔ (κ + 1))) → A → A
open_beside_a_hole = ?
outer g x = zero
outer {π} : {T : Type 0} → ((ℕ → T) → Box (One {π})) → T → ℕ
pick : {A : Type 0} (n : ℕ) → Vec A n → ℕ
pick n v = n
plain A x = let T : Type (_ + 1) = A in x
plain {ℓ} : (A : Type (ℓ ⊔ 1)) → A → A
printed : (A : Type 0) → A → A
printed : (A : Type 0) → A → A
printed : ℕ
printed = ?0
printed A a = let f : A → ?3 A a = λ x. x in f a
printed A a = same {?ℓ7} A a
printed-universe : (A : Type 0) → A → A
printed-universe A a = let T : Type ?ℓ0 = A in a
projected_hole : (k : ℕ) → Vec ℕ k → Vec ℕ k
projected_hole k v = let h : Vec ℕ (?x).fst = v in h
record At {π} (n : ℕ) : Type π where
record Box {α β} (A : Type α) : Type (α ⊔ (β + 1)) where
record Box {π} (A : Type 0) : Type (π + 1) where
record Box {π} (A : Type π) : Type π where
record E : Type ?ℓ0 where
record F {κ} (A : Type κ) : Type (2 ⊔ _) where
record Fml {l} : Type (l + 1) where
record One {π} : Type π where
record One {π} : Type π where
record One {π} : Type π where
record One {π} : Type π where
record One {π} : Type π where
record R {κ} (A : Type κ) : Type _ where
recursive (suc n) = recursive n
recursive zero = ℕ
refused : ℕ
refused = let x = ?0 in zero
rewritten = let e = is in simp (e)
rewritten {l} : Path ℕ (suc (big {l})) (suc zero)
same A a = a
same {ℓ} : (A : Type ℓ) → A → A
several-will-do A a = let T : Type (ℓ ⊔ (_ + 1) ⊔ 2) = A in a
several-will-do {ℓ κ} : (A : Type (ℓ ⊔ (κ + 1) ⊔ 2)) → A → A
Shut : Type 1
shut : Type _
Shut = Type 0
shut = ℕ
step : {n : ℕ} → Vec ℕ n → Vec ℕ n
step v = v
successor : (A : Type 0) → A → A
successor A a = let U : Type (_ + 1) = Type 0 in a
synthesized : (k : ℕ) → ℕ
synthesized k = let h = (?0 k).0 in k
t = ap'' (λ (r : Big). elim (same {1 ⊔ _} Big r) [ big ↦ big ]) big
text x y = record { holds = λ a. One }
the-join-first A = h1 {κ, _} A (Type _)
the-join-first {κ m} : (A : Type (κ ⊔ (m + 1))) → ℕ
the-join-last A = h2 {κ, _} (Type _) A
the-join-last {κ m} : (A : Type (κ ⊔ (m + 1))) → ℕ
the-parameter-alone A a = let T : Type (ℓ ⊔ _) = A in a
the-parameter-alone {ℓ} : (A : Type ℓ) → A → A
the-parameter-drops A a = let U : Type (ℓ ⊔ (_ + 1)) = Type ℓ in a
the-parameter-drops {ℓ} : (A : Type ℓ) → A → A
to-a-dimension : (k : ℕ) → Vec ℕ k → (i : 𝕀) → Vec ℕ k
to-a-dimension k v i = let h : Vec ℕ (?0 k i) = v in h
twice : (k : ℕ) → Vec ℕ k × Vec ℕ (suc k) → ℕ
twice k v = let h : Vec ℕ (?0 k).0 × Vec ℕ (?0 k).0 = v in k
two-blanks A a = let T : Type (_ ⊔ ?ℓ1) = A in a
two-blanks {ℓ} : (A : Type ℓ) → A → A
undecided : ℕ → ℕ
undecided k = let h : ℕ = (?0 k).0 in k
under-a-dimension : (k : ℕ) → Vec ℕ k → (i : 𝕀) → Vec ℕ k
under-a-dimension k v i = let h : Vec ℕ (?2 k i 1) = v in h
under-a-successor A a = let T : Type ((ℓ ⊔ _) + 1) = A in a
under-a-successor A B a = let U : Type ((ℓ ⊔ _) + 1) = Type (ℓ ⊔ κ) in a
under-a-successor A x = let T : Type ((ℓ ⊔ _) + 1) = A in x
under-a-successor {ℓ κ} : (A : Type (κ + 1)) → A → A
under-a-successor {ℓ κ} : (A : Type (κ ⊔ (ℓ + 1))) → A → A
under-a-successor {ℓ κ} : (A : Type ℓ) (B : Type κ) → A → A
under-it : (A : 𝕀 → Type 0) → (g : A 0 → ℕ) → (i : 𝕀) → (x : A i) → [ i = 0 ] → ℕ
under-it A g i x = ?0 (g x)
under-max A a = let T : Type (_ ⊔ 0) = A in a
under-max {ℓ} : (A : Type ℓ) → A → A
under_a_binder : ((n : ℕ) → Vec ℕ n) → ℕ
under_a_binder f = let h : (n : ℕ) → Vec ℕ (?0 n).1 = f in zero
unfolding big
unfolding Shut
unfolding Shut
universe : (A : Type 0) → A → A
universe A a = let T : Type _ = A in a
unsolved : ℕ
unsolved = ?0
use crate::elab::error::ElabErrorKind as EK;
use crate::session::{CheckOptions, Checked, Status, check_file_with};
uses = (family, boxed, inside ℕ zero)
uses = (W, Indexed (Type 0), X, Late)
uses {a b} : ((A : Type a) → (A → Type b) → Type (a ⊔ b)) × Type 2 × Type 1 × Type 3
uses {κ} : (Type κ → Type (2 ⊔ κ)) × Box {0, 2} ℕ × Type 1
waits : ℕ × ℕ → ℕ
waits p = outer (λ h. inner (λ y. (h y).0)) p
waits_too : One {0} → ℕ × ℕ → ℕ
waits_too u p = outer (λ h. at u (λ y. (h y).0)) p
whole : (A : Type 0) → A → A
whole A a = let h : _ = a in h
written : (k : ℕ) → Vec ℕ k → Vec ℕ k
written : (k : ℕ) → Vec ℕ k → Vec ℕ k
written : ℕ
written = _
written = ap'' (λ (r : Big). elim (same {2} Big r) [ big ↦ big ]) big
written k v = let h : Vec ℕ (_ k) = v in h
written k v = let h : Vec ℕ _ = v in h
written-at-a-term : (k : ℕ) → Vec ℕ k → Vec ℕ k
written-at-a-term k v = let h : Vec ℕ (_ (suc k)) = v in h
written_and_projected : (k : ℕ) → Vec ℕ k → Vec ℕ k
written_and_projected k v = let h : Vec ℕ (_).0 = v in h
wrong A = box A
wrong {π} : (A : Type π) → Box ℕ
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
